module

public import ExperimentLib.Papers.Kurennoy.Moments
public import Mathlib.Probability.Moments.Covariance

/-!
# EARL within the linear reweighting class (Proposition 3.1)

Every estimator `τ̂_c` of the class (11) splits as `q c(1) τ̂_EARL + c(0) τ̂_U` (eq. (39)). Under
A2(ii) the would-be assignments of unallocated randomisation units carry no information, so
`E[τ̂_U] = 0`; if, in addition, A4 holds and the conditional second moments `m_a` also exclude
would-be assignments, `τ̂_U` is uncorrelated with `τ̂_EARL`. Hence `E[τ̂_c] = q c(1) E[τ̂_EARL]`
and, when `q c(1) = 1`, `Var(τ̂_c) = Var(τ̂_EARL) + c(0)² Var(τ̂_U)`.

## Main definitions

* `UnallocInv`: invariance under changing the assignment of one unallocated unit.
* `SecondMomentExcl`: the second-moment exclusion hypothesis of Proposition 3.1.

## Main results

* `integral_estCRV_eq`: `E[τ̂_c] = q c(1) E[τ̂_EARL]` under A1 and A2(ii).
* `integral_tauU_mul_earlRV`: `E[τ̂_U τ̂_EARL] = 0`.
* `variance_estCRV` (**Proposition 3.1(b)**): the variance decomposition.
* `prop_3_1_a`, `prop_3_1_a_gate` (**Proposition 3.1(a)**): the characterisation `q c(1) = 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Kurennoy

open Bipartite (ind)

universe u v w

variable {R : Type u} {A : Type v} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]

/-! ### Invariance under the would-be assignment of an unallocated unit -/

/-- `k` does not change when the assignment of an unallocated unit `r` is switched. -/
def UnallocInv (k : Cfg R → ℝ) : Prop :=
  ∀ c r, k (Function.update c r (false, true)) = k (Function.update c r (false, false))

lemma ExclWouldBe.unallocInv {Da : Finset R} {f : Cfg R → ℝ} (hf : ExclWouldBe Da f) :
    UnallocInv f := fun c r => by
  refine hf _ _ (fun r' => ?_) (fun r' _ hs => ?_)
  · by_cases hr : r' = r
    · subst hr; simp
    · simp [Function.update_of_ne hr]
  · by_cases hr : r' = r
    · subst hr; simp at hs
    · simp [Function.update_of_ne hr]

lemma ExclWouldBe.mono {Da Db : Finset R} {f : Cfg R → ℝ} (hf : ExclWouldBe Da f)
    (hab : Da ⊆ Db) : ExclWouldBe Db f := fun c c' h1 h2 =>
  hf c c' h1 fun r hr => h2 r (hab hr)

lemma UnallocInv.mul {k l : Cfg R → ℝ} (hk : UnallocInv k) (hl : UnallocInv l) :
    UnallocInv fun c => k c * l c := fun c r => by simp only [hk c r, hl c r]

lemma unallocInv_phi (q p : ℝ) (D : A → Finset R) (a : A) : UnallocInv (phi q p D a) :=
  fun c r => by
    simp only [phi, phiC]
    refine Finset.sum_congr rfl fun r' _ => ?_
    by_cases hr : r' = r
    · subst hr; simp [wEarl, ind]
    · simp [Function.update_of_ne hr]

variable {q p : ℝ}

/-- `E[φ^U_a k] = 0` for every `k` invariant under unallocated assignments. -/
lemma E_phiU_mul_eq_zero (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (D : A → Finset R) (a : A) {k : Cfg R → ℝ} (hk : UnallocInv k) :
    (dA1 hq0 hq1 hp0 hp1).E (fun c => phiU p D a c * k c) = 0 := by
  have hpt : ∀ c, phiU p D a c * k c =
      ∑ r ∈ D a, (1 - ind (c r).1) * zt p (c r).2 * k c := fun c => by
    rw [phiU, phiC, Finset.sum_mul]
  rw [FiniteDesign.E_congr _ hpt, FiniteDesign.E_sum]
  exact Finset.sum_eq_zero fun r _ => E_unalloc_mul_eq_zero hq0 hq1 hp0 hp1 r k (hk · r)

/-! ### Moments of the estimators of class (11) -/

variable {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {S Z : Ω → R → Bool}

lemma Assumption1.memLp_comp_mul (h : Assumption1 q p P S Z) (g : Cfg R → ℝ) {f : Ω → ℝ}
    (hf : MemLp f 2 P) : MemLp (fun ω => g (cfg S Z ω) * f ω) 2 P :=
  hf.of_le_mul (c := ∑ c', |g c'|)
    (((measurable_of_finite g).comp h.measurable_cfg).aestronglyMeasurable.mul
      hf.aestronglyMeasurable)
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (Assumption1.abs_le_sum g _) (abs_nonneg _))

lemma Assumption1.integrable_estCRV (h : Assumption1 q p P S Z) (w : Bool → ℝ) (D : A → Finset R)
    {Y : A → Ω → ℝ} (hY : ∀ a, Integrable (Y a) P) : Integrable (estCRV w p D S Z Y) P :=
  (integrable_finsetSum _ fun a _ => h.integrable_comp_mul (phiC w p D a) (hY a)).const_mul _

lemma Assumption1.memLp_estCRV (h : Assumption1 q p P S Z) (w : Bool → ℝ) (D : A → Finset R)
    {Y : A → Ω → ℝ} (hY : ∀ a, MemLp (Y a) 2 P) : MemLp (estCRV w p D S Z Y) 2 P := by
  have : estCRV w p D S Z Y = fun ω =>
      (1 / (Fintype.card A : ℝ)) * ∑ a, phiC w p D a (cfg S Z ω) * Y a ω := rfl
  rw [this]
  exact (memLp_finsetSum _ fun a _ => h.memLp_comp_mul (phiC w p D a) (hY a)).const_mul _

/-- `E[τ̂_c] = N⁻¹ ∑_a E_design[w-weight_a e_a]` under A1. -/
theorem integral_estCRV (h : Assumption1 q p P S Z) (w : Bool → ℝ) (D : A → Finset R)
    {Y : A → Ω → ℝ} (hY : ∀ a, Integrable (Y a) P) :
    ∫ ω, estCRV w p D S Z Y ω ∂P =
      (1 / (Fintype.card A : ℝ)) * ∑ a, h.design.E fun c => phiC w p D a c * eOf P S Z Y a c := by
  simp only [estCRV, estC]
  rw [integral_const_mul, integral_finsetSum _ fun a _ => h.integrable_comp_mul _ (hY a)]
  congr 1
  exact Finset.sum_congr rfl fun a _ => integral_comp_cfg_mul_eq h hY (phiC w p D a) a

/-- `E[τ̂_U] = 0` under A1 and A2(ii). -/
theorem integral_tauU (h : Assumption1 q p P S Z) (D : A → Finset R) {Y : A → Ω → ℝ}
    (hY : ∀ a, Integrable (Y a) P) (h2 : ∀ a, ExclWouldBe (D a) (eOf P S Z Y a)) :
    ∫ ω, estCRV (fun b => 1 - ind b) p D S Z Y ω ∂P = 0 := by
  rw [integral_estCRV h _ D hY]
  exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ =>
    E_phiU_mul_eq_zero h.q_pos h.q_lt_one h.p_pos h.p_lt_one D a (h2 a).unallocInv)

/-- The pointwise decomposition (39): `τ̂_c = q c(1) τ̂_EARL + c(0) τ̂_U`. -/
lemma estCRV_eq (hq : q ≠ 0) (w : Bool → ℝ) (D : A → Finset R) (Y : A → Ω → ℝ) :
    estCRV w p D S Z Y = fun ω => q * w true * earlRV q p D S Z Y ω +
      w false * estCRV (fun b => 1 - ind b) p D S Z Y ω := by
  funext ω; exact estC_eq hq w D _ _

/-- **Proposition 3.1, expectation.** Under A1 and A2(ii), `E[τ̂_c] = q c(1) E[τ̂_EARL]`. -/
theorem integral_estCRV_eq (h : Assumption1 q p P S Z) (w : Bool → ℝ) (D : A → Finset R)
    {Y : A → Ω → ℝ} (hY : ∀ a, Integrable (Y a) P)
    (h2 : ∀ a, ExclWouldBe (D a) (eOf P S Z Y a)) :
    ∫ ω, estCRV w p D S Z Y ω ∂P = q * w true * ∫ ω, earlRV q p D S Z Y ω ∂P := by
  rw [estCRV_eq h.q_pos.ne' w D Y, integral_add, integral_const_mul, integral_const_mul,
    integral_tauU h D hY h2, mul_zero, add_zero]
  · exact (h.integrable_estCRV _ D hY).const_mul _
  · exact (h.integrable_estCRV _ D hY).const_mul _

/-- **The second-moment exclusion hypothesis of Proposition 3.1.** For every `a`,
`m_a(s, z) = E[Y_a² | S = s, Z = z]` satisfies `m_a(s, z) = m_a(s, z')` whenever `z_r = z'_r` for
all `r` with `s_r = 1`. -/
def SecondMomentExcl (P : Measure Ω) (S Z : Ω → R → Bool) (Y : A → Ω → ℝ) : Prop :=
  ∀ a, ExclWouldBe Finset.univ (condMean P S Z (fun ω => Y a ω ^ 2))

/-- Under A1, A2(ii), A4 and the second-moment exclusion, the conditional cross moments
`E[Y_a Y_{a'} | S, Z]` are invariant under unallocated assignments. -/
lemma unallocInv_condMean_mul (h : Assumption1 q p P S Z) (D : A → Finset R) {Y : A → Ω → ℝ}
    (h2 : ∀ a, ExclWouldBe (D a) (eOf P S Z Y a)) (h4 : Assumption4 P S Z Y)
    (hm : SecondMomentExcl P S Z Y) (a a' : A) :
    UnallocInv (condMean P S Z fun ω => Y a ω * Y a' ω) := by
  by_cases hpair : a = a'
  · subst hpair
    simpa only [sq] using (hm a).unallocInv
  · have : condMean P S Z (fun ω => Y a ω * Y a' ω) = fun c =>
        eOf P S Z Y a c * eOf P S Z Y a' c := funext (lemma_A_1_a h h4 hpair)
    rw [this]
    exact (h2 a).unallocInv.mul (h2 a').unallocInv

/-- `E[τ̂_U τ̂_EARL] = 0` under A1, A2(ii), A4 and the second-moment exclusion. -/
theorem integral_tauU_mul_earlRV (h : Assumption1 q p P S Z) (D : A → Finset R)
    {Y : A → Ω → ℝ} (h2 : ∀ a, ExclWouldBe (D a) (eOf P S Z Y a)) (h4 : Assumption4 P S Z Y)
    (hm : SecondMomentExcl P S Z Y) :
    ∫ ω, estCRV (fun b => 1 - ind b) p D S Z Y ω * earlRV q p D S Z Y ω ∂P = 0 := by
  have hL2 := h4.1
  set N := (1 / (Fintype.card A : ℝ))
  have hpt : (fun ω => estCRV (fun b => 1 - ind b) p D S Z Y ω * earlRV q p D S Z Y ω) =
      fun ω => N * N * ∑ a, ∑ a', (fun c => phiU p D a c * phi q p D a' c) (cfg S Z ω) *
        (Y a ω * Y a' ω) := by
    funext ω
    simp only [estCRV, earlRV, earl, estC, phiU, phi, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by simp only [N]; ring
  rw [hpt, integral_const_mul, integral_finsetSum]
  · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ => ?_)
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun a' _ => ?_
      refine (integral_comp_mul_mul_eq h hL2
        (fun c => phiU p D a c * phi q p D a' c) a a').trans ?_
      have := E_phiU_mul_eq_zero h.q_pos h.q_lt_one h.p_pos h.p_lt_one D a
        ((unallocInv_phi q p D a').mul (unallocInv_condMean_mul h D h2 h4 hm a a'))
      rw [← this]
      exact FiniteDesign.E_congr _ fun c => by ring
    · exact fun a' _ => h.integrable_comp_mul (fun c => phiU p D a c * phi q p D a' c)
        (integrable_mul_of_memLp (hL2 a) (hL2 a'))
  · exact fun a _ => integrable_finsetSum _ fun a' _ =>
      h.integrable_comp_mul (fun c => phiU p D a c * phi q p D a' c)
        (integrable_mul_of_memLp (hL2 a) (hL2 a'))

/-- **Proposition 3.1(b).** Under A1, A2(ii), A4 and the second-moment exclusion, for every
allocation weight `c` with `q c(1) = 1`, `Var(τ̂_c) = Var(τ̂_EARL) + c(0)² Var(τ̂_U)`. -/
theorem variance_estCRV (h : Assumption1 q p P S Z) (D : A → Finset R) {Y : A → Ω → ℝ}
    (h2 : ∀ a, ExclWouldBe (D a) (eOf P S Z Y a)) (h4 : Assumption4 P S Z Y)
    (hm : SecondMomentExcl P S Z Y) (w : Bool → ℝ) (hw : q * w true = 1) :
    variance (estCRV w p D S Z Y) P = variance (earlRV q p D S Z Y) P +
      w false ^ 2 * variance (estCRV (fun b => 1 - ind b) p D S Z Y) P := by
  have hL2 := h4.1
  have hI : ∀ a, Integrable (Y a) P := fun a => (hL2 a).integrable one_le_two
  have hE : MemLp (earlRV q p D S Z Y) 2 P := h.memLp_estCRV (wEarl q) D hL2
  have hU := h.memLp_estCRV (fun b => 1 - ind b) D hL2
  rw [estCRV_eq h.q_pos.ne' w D Y, hw]
  simp only [one_mul]
  rw [show (fun ω => earlRV q p D S Z Y ω + w false * estCRV (fun b => 1 - ind b) p D S Z Y ω) =
    earlRV q p D S Z Y + fun ω => w false * estCRV (fun b => 1 - ind b) p D S Z Y ω from rfl,
    variance_add hE (hU.const_mul _), variance_const_mul, covariance_const_mul_right,
    covariance_eq_sub hE hU, integral_tauU h D hI h2]
  have hc : ∫ ω, (earlRV q p D S Z Y * estCRV (fun b => 1 - ind b) p D S Z Y) ω ∂P = 0 := by
    simp only [Pi.mul_apply, mul_comm (earlRV q p D S Z Y _)]
    exact integral_tauU_mul_earlRV h D h2 h4 hm
  rw [hc]; ring

/-- **Proposition 3.1(b), consequence.** `Var(τ̂_c) ≥ Var(τ̂_EARL)`, with equality if and only if
`c(0) = 0` or `Var(τ̂_U) = 0`. -/
theorem variance_earlRV_le (h : Assumption1 q p P S Z) (D : A → Finset R) {Y : A → Ω → ℝ}
    (h2 : ∀ a, ExclWouldBe (D a) (eOf P S Z Y a)) (h4 : Assumption4 P S Z Y)
    (hm : SecondMomentExcl P S Z Y) (w : Bool → ℝ) (hw : q * w true = 1) :
    variance (earlRV q p D S Z Y) P ≤ variance (estCRV w p D S Z Y) P ∧
      (variance (estCRV w p D S Z Y) P = variance (earlRV q p D S Z Y) P ↔
        w false = 0 ∨ variance (estCRV (fun b => 1 - ind b) p D S Z Y) P = 0) := by
  rw [variance_estCRV h D h2 h4 hm w hw]
  have hv := variance_nonneg (estCRV (fun b => 1 - ind b) p D S Z Y) P
  refine ⟨le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hv), ?_⟩
  rw [add_eq_left, mul_eq_zero, pow_eq_zero_iff two_ne_zero]

/-! ### Proposition 3.1(a): the witness `Y_a = F_a` -/

lemma exclWouldBe_Fsh (D : A → Finset R) (a : A) : ExclWouldBe (D a) (Fsh D a) :=
  fun c c' h1 h2 => by
    simp only [Fsh]; congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [← h1 r]
    cases hs : (c r).1
    · simp [ind]
    · rw [h2 r hr hs]

lemma assumption2_Fsh (D : A → Finset R) : Assumption2 D (Fsh D) :=
  fun a => ⟨Fsh_isLocal D a, exclWouldBe_Fsh D a⟩

/-- **A3\* implies A2**, as the paper says after A3\*: `G_a` and `F_a` read only the cells of
`D(a)`, `G_a` does not read `z`, and `F_a` reads `z_r` only where `s_r = 1`. -/
theorem Assumption3Star.assumption2 {D : A → Finset R} {e : A → Cfg R → ℝ}
    (h : Assumption3Star D e) : Assumption2 D e := fun a => by
  obtain ⟨B, hB⟩ := h a
  refine ⟨fun c c' hcc => ?_, fun c c' h1 h2 => ?_⟩
  · rw [hB, hB, Gsh_isLocal D a c c' hcc, Fsh_isLocal D a c c' hcc]
  · have hG : Gsh D a c = Gsh D a c' := by simp only [Gsh, h1]
    rw [hB, hB, hG, exclWouldBe_Fsh D a c c' h1 h2]

lemma memLp_comp_cfg (h : Assumption1 q p P S Z) (g : Cfg R → ℝ) :
    MemLp (fun ω => g (cfg S Z ω)) 2 P :=
  MemLp.of_bound ((measurable_of_finite g).comp h.measurable_cfg).aestronglyMeasurable
    (∑ c', |g c'|) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact Assumption1.abs_le_sum g _)

/-- Outcomes that are functions of the configuration satisfy A4 (with zero errors). -/
lemma assumption4_comp_cfg (h : Assumption1 q p P S Z) (g : A → Cfg R → ℝ) :
    Assumption4 P S Z (fun a ω => g a (cfg S Z ω)) := by
  have he : ∀ a, eOf P S Z (fun a ω => g a (cfg S Z ω)) a = g a := fun a =>
    funext (condMean_comp_cfg h (g a))
  have herr : ∀ a, err P S Z (fun a ω => g a (cfg S Z ω)) a = fun _ => 0 := fun a => by
    funext ω; simp [err, he]
  refine ⟨fun a => memLp_comp_cfg h (g a), fun a a' _ c => ?_⟩
  simp only [herr, mul_zero]
  have h0 : condMean P S Z (fun _ : Ω => (0 : ℝ)) c = 0 := by simp [condMean]
  rw [h0, zero_mul]

/-- Outcomes that are functions of `(S, Z)` with an `A2(ii)`-type square satisfy the
second-moment exclusion. -/
lemma secondMomentExcl_comp_cfg (h : Assumption1 q p P S Z) (D : A → Finset R)
    (g : A → Cfg R → ℝ) (hg : ∀ a, ExclWouldBe (D a) (g a)) :
    SecondMomentExcl P S Z (fun a ω => g a (cfg S Z ω)) := fun a => by
  have : condMean P S Z (fun ω => g a (cfg S Z ω) ^ 2) = fun c => g a c ^ 2 :=
    funext (condMean_comp_cfg h (fun c => g a c ^ 2))
  rw [this]
  exact fun c c' h1 h2 => by
    show g a c ^ 2 = g a c' ^ 2
    rw [((hg a).mono (Finset.subset_univ _)) c c' h1 h2]

/-- In the witness model, `E[τ̂_EARL] = N⁻¹ #{a : D(a) ≠ ∅} > 0` when some connection exists. -/
lemma integral_earlRV_Fsh_pos (h : Assumption1 q p P S Z) (D : A → Finset R)
    (hC : ∃ a, (D a).Nonempty) :
    0 < ∫ ω, earlRV q p D S Z (fun a ω => Fsh D a (cfg S Z ω)) ω ∂P := by
  set Y : A → Ω → ℝ := fun a ω => Fsh D a (cfg S Z ω)
  have he : eOf P S Z Y = Fsh D := funext fun a => funext (condMean_comp_cfg h (Fsh D a))
  have hY : ∀ a, Integrable (Y a) P := fun a => h.integrable_comp (Fsh D a)
  rw [earl_unbiased h D hY (by rw [he]; exact assumption2_Fsh D)
    (by rw [he]; exact Fsh_additive D), he, gate]
  obtain ⟨a₀, ha₀⟩ := hC
  have hA : (0 : ℝ) < Fintype.card A := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨a₀⟩
  refine mul_pos (by positivity) ?_
  simp only [gammaA_Fsh]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun a => if (D a).Nonempty then
    (1 : ℝ) else 0) (fun a _ => by split_ifs <;> norm_num) (Finset.mem_univ a₀))
  simp [ha₀]

/-- **Proposition 3.1(a).** Fix the graph, `q, p ∈ (0, 1)`, and an allocation weight `c`, and
suppose the graph has a connection. Then `E[τ̂_c] = E[τ̂_EARL]` for every model satisfying A1,
A2, A4 and the second-moment exclusion if and only if `q c(1) = 1`. -/
theorem prop_3_1_a (D : A → Finset R) (hC : ∃ a, (D a).Nonempty) (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (w : Bool → ℝ) :
    (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (S Z : Ω → R → Bool) (Y : A → Ω → ℝ), Assumption1 q p P S Z →
        Assumption2 D (eOf P S Z Y) → Assumption4 P S Z Y → SecondMomentExcl P S Z Y →
        ∫ ω, estCRV w p D S Z Y ω ∂P = ∫ ω, earlRV q p D S Z Y ω ∂P) ↔ q * w true = 1 := by
  constructor
  · intro hall
    have h1 := assumption1_witness (R := R) hq0 hq1 hp0 hp1
    set P := P₀ (R := R) q p hq0.le hq1.le hp0.le hp1.le
    set Y : A → Ω₀ R → ℝ := fun a ω => Fsh D a (cfg S₀ Z₀ ω)
    have he : eOf P S₀ Z₀ Y = Fsh D := funext fun a => funext (condMean_comp_cfg h1 (Fsh D a))
    have h2 : Assumption2 D (eOf P S₀ Z₀ Y) := by rw [he]; exact assumption2_Fsh D
    have heq := hall (Ω₀ R) P S₀ Z₀ Y h1 h2 (assumption4_comp_cfg h1 (Fsh D))
      (secondMomentExcl_comp_cfg h1 D (Fsh D) (exclWouldBe_Fsh D))
    rw [integral_estCRV_eq h1 w D (fun a => h1.integrable_comp (Fsh D a))
      (fun a => (h2 a).2)] at heq
    have hpos := integral_earlRV_Fsh_pos h1 D hC (q := q) (p := p)
    have : (q * w true - 1) * ∫ ω, earlRV q p D S₀ Z₀ Y ω ∂P = 0 := by
      rw [sub_mul, heq]; ring
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hpos.ne'
  · intro hw Ω _ P _ S Z Y h1 h2 h4 _
    rw [integral_estCRV_eq h1 w D (fun a => (h4.1 a).integrable one_le_two)
      (fun a => (h2 a).2), hw, one_mul]

/-- **Proposition 3.1(a), "in particular".** Under the same conditions, `τ̂_c` is unbiased for
the GATE for every model satisfying A1, A2, A3, A4 and the second-moment exclusion if and only
if `q c(1) = 1`. -/
theorem prop_3_1_a_gate (D : A → Finset R) (hC : ∃ a, (D a).Nonempty) (hq0 : 0 < q)
    (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1) (w : Bool → ℝ) :
    (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (S Z : Ω → R → Bool) (Y : A → Ω → ℝ), Assumption1 q p P S Z →
        Assumption2 D (eOf P S Z Y) → Assumption3 (eOf P S Z Y) → Assumption4 P S Z Y →
        SecondMomentExcl P S Z Y →
        ∫ ω, estCRV w p D S Z Y ω ∂P = gate (eOf P S Z Y)) ↔ q * w true = 1 := by
  constructor
  · intro hall
    have h1 := assumption1_witness (R := R) hq0 hq1 hp0 hp1
    set P := P₀ (R := R) q p hq0.le hq1.le hp0.le hp1.le
    set Y : A → Ω₀ R → ℝ := fun a ω => Fsh D a (cfg S₀ Z₀ ω)
    have he : eOf P S₀ Z₀ Y = Fsh D := funext fun a => funext (condMean_comp_cfg h1 (Fsh D a))
    have h2 : Assumption2 D (eOf P S₀ Z₀ Y) := by rw [he]; exact assumption2_Fsh D
    have h3 : Assumption3 (eOf P S₀ Z₀ Y) := by rw [he]; exact Fsh_additive D
    have hI : ∀ a, Integrable (Y a) P := fun a => h1.integrable_comp (Fsh D a)
    have heq := hall (Ω₀ R) P S₀ Z₀ Y h1 h2 h3 (assumption4_comp_cfg h1 (Fsh D))
      (secondMomentExcl_comp_cfg h1 D (Fsh D) (exclWouldBe_Fsh D))
    rw [integral_estCRV_eq h1 w D hI (fun a => (h2 a).2), ← earl_unbiased h1 D hI h2 h3] at heq
    have hpos := integral_earlRV_Fsh_pos h1 D hC (q := q) (p := p)
    have : (q * w true - 1) * ∫ ω, earlRV q p D S₀ Z₀ Y ω ∂P = 0 := by
      rw [sub_mul, heq]; ring
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hpos.ne'
  · intro hw Ω _ P _ S Z Y h1 h2 h3 h4 _
    have hI : ∀ a, Integrable (Y a) P := fun a => (h4.1 a).integrable one_le_two
    rw [integral_estCRV_eq h1 w D hI (fun a => (h2 a).2), hw, one_mul,
      earl_unbiased h1 D hI h2 h3]

end ExperimentLib.Kurennoy
