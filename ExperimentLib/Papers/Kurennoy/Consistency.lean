module

public import ExperimentLib.Papers.Kurennoy.Moments
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Moments.Variance

import PaperLib.Statistics.Dependence.Correlation

/-!
# Moment bounds and consistency: Lemma A.3, Theorem 3.3 and Lemma A.4

## Main results

* `lemma_A_3`: `E|γ̂_a - γ_a|^k ≤ (2K_w)^k E|Y_a|^k` for `k = 1, …, K`.
* `card_overlap_le`: a unit shares a randomisation unit with at most `d_A d_R` units.
* `mse_earlRV_le`: the finite-`N` mean squared error bound
  `E[(τ̂_EARL - GATE)²] ≤ 4 K_w² L d_A d_R / N` (eq. (O) of the proof of Theorem 3.3).
* `earl_consistent` (**Theorem 3.3**): `τ̂_EARL - GATE → 0` in probability along a sequence of
  experiments on one probability space with `d_R d_A³ = o(N)`.
* `lemma_A_4`: the Chebyshev bound behind the paper's `O_p` statement.

## References

* [kurennoy2026earl], Appendix A.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace ExperimentLib.Kurennoy

open Bipartite (ind)

section OneExperiment

variable {R A : Type*} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {q p : ℝ} {S Z : Ω → R → Bool}

/-- The unit-level error `γ̂_a - γ_a = φ_a Y_a - γ_a`. -/
noncomputable def gerr (q p : ℝ) (D : A → Finset R) (P : Measure Ω) (S Z : Ω → R → Bool)
    (Y : A → Ω → ℝ) (a : A) (ω : Ω) : ℝ :=
  phi q p D a (cfg S Z ω) * Y a ω - gammaA (eOf P S Z Y a)

lemma measurable_phi_cfg (h : Assumption1 q p P S Z) (D : A → Finset R) (a : A) :
    Measurable fun ω => phi q p D a (cfg S Z ω) :=
  (measurable_of_finite _).comp h.measurable_cfg

/-- `|γ_a| ≤ K_w E|Y_a|` under A1-A3 (eq. (ga-bound), first part). -/
lemma abs_gammaA_le (h : Assumption1 q p P S Z) (D : A → Finset R) {Y : A → Ω → ℝ}
    (hY : ∀ a, Integrable (Y a) P) (h2 : Assumption2 D (eOf P S Z Y))
    (h3 : Assumption3 (eOf P S Z Y)) (a : A) :
    |gammaA (eOf P S Z Y a)| ≤ Kw q p D * ∫ ω, |Y a ω| ∂P := by
  rw [← remark_1 h D hY h2 h3 a, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) ((hY a).abs.const_mul _) (ae_of_all _ fun ω => ?_))
  dsimp only
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_phi_le h.q_pos h.p_pos h.p_lt_one D a _) (abs_nonneg _)

/-- Jensen: `(E|Y|)^k ≤ E|Y|^k` on a probability space. -/
lemma integral_abs_pow_le {f : Ω → ℝ} (hf : Integrable f P) {k : ℕ}
    (hfk : Integrable (fun ω => |f ω| ^ k) P) :
    (∫ ω, |f ω| ∂P) ^ k ≤ ∫ ω, |f ω| ^ k ∂P :=
  (convexOn_pow k).map_integral_le (continuous_pow k).continuousOn isClosed_Ici
    (ae_of_all _ fun ω => abs_nonneg (f ω)) hf.abs hfk

/-- **Lemma A.3**, for one order `k ≥ 1` with `E|Y_a|^k < ∞`. -/
theorem abs_gerr_pow_integral_le (h : Assumption1 q p P S Z) (D : A → Finset R)
    {Y : A → Ω → ℝ} (hY : ∀ a, Integrable (Y a) P) (h2 : Assumption2 D (eOf P S Z Y))
    (h3 : Assumption3 (eOf P S Z Y)) (a : A) {k : ℕ} (hk : 1 ≤ k) (hYk : MemLp (Y a) k P) :
    Integrable (fun ω => |gerr q p D P S Z Y a ω| ^ k) P ∧
      ∫ ω, |gerr q p D P S Z Y a ω| ^ k ∂P ≤ (2 * Kw q p D) ^ k * ∫ ω, |Y a ω| ^ k ∂P := by
  set K := Kw q p D
  set M := ∫ ω, |Y a ω| ∂P
  have hK0 : 0 ≤ K := Kw_nonneg h.q_pos h.p_pos h.p_lt_one D
  have hM0 : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  have hYk' : Integrable (fun ω => |Y a ω| ^ k) P := by
    simpa [Real.norm_eq_abs] using hYk.integrable_norm_pow (by omega)
  have hγ := abs_gammaA_le h D hY h2 h3 a
  -- pointwise bound
  have hpt : ∀ ω, |gerr q p D P S Z Y a ω| ^ k ≤
      2 ^ (k - 1) * ((K * |Y a ω|) ^ k + (K * M) ^ k) := fun ω => by
    have h1 : |gerr q p D P S Z Y a ω| ≤ K * |Y a ω| + K * M := by
      rw [gerr]
      refine (abs_sub _ _).trans (add_le_add ?_ hγ)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_phi_le h.q_pos h.p_pos h.p_lt_one D a _)
        (abs_nonneg _)
    exact (pow_le_pow_left₀ (abs_nonneg _) h1 k).trans
      (add_pow_le (by positivity) (by positivity) k)
  have hbound_int : Integrable (fun ω => 2 ^ (k - 1) * ((K * |Y a ω|) ^ k + (K * M) ^ k)) P := by
    simp_rw [mul_pow]
    exact ((hYk'.const_mul _).add (integrable_const _)).const_mul _
  have hmeas : AEStronglyMeasurable (fun ω => |gerr q p D P S Z Y a ω| ^ k) P := by
    have : AEMeasurable (fun ω => gerr q p D P S Z Y a ω) P :=
      ((measurable_phi_cfg h D a).aemeasurable.mul (hY a).aemeasurable).sub_const _
    exact ((continuous_abs.measurable.comp_aemeasurable this).pow_const k).aestronglyMeasurable
  have hint : Integrable (fun ω => |gerr q p D P S Z Y a ω| ^ k) P :=
    hbound_int.mono' hmeas (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt ω)
  refine ⟨hint, ?_⟩
  have hJ : M ^ k ≤ ∫ ω, |Y a ω| ^ k ∂P := integral_abs_pow_le (hY a) hYk'
  calc ∫ ω, |gerr q p D P S Z Y a ω| ^ k ∂P
      ≤ ∫ ω, 2 ^ (k - 1) * ((K * |Y a ω|) ^ k + (K * M) ^ k) ∂P :=
        integral_mono hint hbound_int hpt
    _ = 2 ^ (k - 1) * (K ^ k * ∫ ω, |Y a ω| ^ k ∂P + K ^ k * M ^ k) := by
        simp_rw [mul_pow]
        rw [integral_const_mul, integral_add (hYk'.const_mul _) (integrable_const _),
          integral_const_mul, integral_const]
        simp
    _ ≤ 2 ^ (k - 1) * (K ^ k * ∫ ω, |Y a ω| ^ k ∂P + K ^ k * ∫ ω, |Y a ω| ^ k ∂P) := by
        gcongr
    _ = (2 * K) ^ k * ∫ ω, |Y a ω| ^ k ∂P := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        simp only [Nat.add_sub_cancel, mul_pow, pow_succ]
        ring

/-- **Lemma A.3.** Under A1, A2 and A3, if every outcome has a finite absolute moment of order
`K ≥ 1`, then `E|γ̂_a - γ_a|^k ≤ (2K_w)^k E|Y_a|^k` for each `k = 1, …, K`. -/
theorem lemma_A_3 (h : Assumption1 q p P S Z) (D : A → Finset R) {Y : A → Ω → ℝ} {K : ℕ}
    (hK : 1 ≤ K) (hYK : ∀ a, MemLp (Y a) K P) (h2 : Assumption2 D (eOf P S Z Y))
    (h3 : Assumption3 (eOf P S Z Y)) (a : A) {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    ∫ ω, |phi q p D a (cfg S Z ω) * Y a ω - gammaA (eOf P S Z Y a)| ^ k ∂P ≤
      (2 * Kw q p D) ^ k * ∫ ω, |Y a ω| ^ k ∂P := by
  have hY : ∀ a, Integrable (Y a) P := fun a =>
    ((hYK a).mono_exponent (by exact_mod_cast hK)).integrable le_rfl
  exact (abs_gerr_pow_integral_le h D hY h2 h3 a hk1
    ((hYK a).mono_exponent (by exact_mod_cast hkK))).2

/-- `E[(γ̂_a - γ_a)²] ≤ 4 K_w² E[Y_a²]` (Lemma A.3 with `k = 2`), with integrability. -/
lemma gerr_sq_integral_le (h : Assumption1 q p P S Z) (D : A → Finset R) {Y : A → Ω → ℝ}
    (hL2 : ∀ a, MemLp (Y a) 2 P) (h2 : Assumption2 D (eOf P S Z Y))
    (h3 : Assumption3 (eOf P S Z Y)) (a : A) :
    Integrable (fun ω => gerr q p D P S Z Y a ω ^ 2) P ∧
      ∫ ω, gerr q p D P S Z Y a ω ^ 2 ∂P ≤ 4 * Kw q p D ^ 2 * ∫ ω, Y a ω ^ 2 ∂P := by
  have hY : ∀ a, Integrable (Y a) P := fun a => (hL2 a).integrable one_le_two
  obtain ⟨hi, hle⟩ := abs_gerr_pow_integral_le h D hY h2 h3 a (k := 2) one_le_two
    (by exact_mod_cast hL2 a)
  simp only [sq_abs] at hi hle
  refine ⟨hi, hle.trans_eq ?_⟩
  ring

/-! ### Counting overlapping pairs -/

/-- An analysis unit shares a randomisation unit with at most `d_A d_R` analysis units. -/
lemma card_overlap_le (D : A → Finset R) (a : A) :
    (univ.filter fun a' => ¬ Disjoint (D a) (D a')).card ≤ dA D * dR D := by
  have hsub : (univ.filter fun a' => ¬ Disjoint (D a) (D a')) ⊆
      (D a).biUnion fun r => univ.filter fun a' => r ∈ D a' := by
    intro a' ha'
    simp only [mem_filter, mem_univ, true_and, Finset.not_disjoint_iff] at ha'
    obtain ⟨r, hr, hr'⟩ := ha'
    exact mem_biUnion.mpr ⟨r, hr, by simpa using hr'⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ r ∈ D a, (univ.filter fun a' => r ∈ D a').card := card_biUnion_le
    _ ≤ ∑ _r ∈ D a, dR D := sum_le_sum fun r _ =>
        Finset.le_sup (f := fun r => (univ.filter fun a' => r ∈ D a').card) (mem_univ r)
    _ = (D a).card * dR D := by rw [sum_const, smul_eq_mul]
    _ ≤ dA D * dR D := Nat.mul_le_mul_right _ (card_le_dA D a)

/-! ### The mean squared error -/

lemma memLp_gerr (h : Assumption1 q p P S Z) (D : A → Finset R) {Y : A → Ω → ℝ}
    (hL2 : ∀ a, MemLp (Y a) 2 P) (a : A) : MemLp (gerr q p D P S Z Y a) 2 P := by
  have hm : MemLp (fun ω => phi q p D a (cfg S Z ω) * Y a ω) 2 P :=
    (hL2 a).of_le_mul (c := Kw q p D)
      ((measurable_phi_cfg h D a).aestronglyMeasurable.mul (hL2 a).aestronglyMeasurable)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_phi_le h.q_pos h.p_pos h.p_lt_one D a _)
          (abs_nonneg _))
  exact hm.sub (memLp_const _)

/-- `τ̂_EARL - GATE = N⁻¹ ∑_a (γ̂_a - γ_a)`. -/
lemma earlRV_sub_gate (D : A → Finset R) (P : Measure Ω) (Y : A → Ω → ℝ) (ω : Ω) :
    earlRV q p D S Z Y ω - gate (eOf P S Z Y) =
      (1 / (Fintype.card A : ℝ)) * ∑ a, gerr q p D P S Z Y a ω := by
  simp only [earlRV, earl, estC, gate, gerr, phi, Finset.sum_sub_distrib, mul_sub]

/-- **The mean squared error bound** (eq. (O) in the proof of Theorem 3.3). Under A1-A4 and
`E[Y_a²] ≤ L`, `E[(τ̂_EARL - GATE)²] ≤ 4 K_w² L d_A d_R / N`. -/
theorem mse_earlRV_le (h : Assumption1 q p P S Z) (D : A → Finset R) {Y : A → Ω → ℝ}
    (h2 : Assumption2 D (eOf P S Z Y)) (h3 : Assumption3 (eOf P S Z Y))
    (h4 : Assumption4 P S Z Y) {L : ℝ} (hL : ∀ a, ∫ ω, Y a ω ^ 2 ∂P ≤ L) :
    ∫ ω, (earlRV q p D S Z Y ω - gate (eOf P S Z Y)) ^ 2 ∂P ≤
      4 * Kw q p D ^ 2 * L * dA D * dR D / Fintype.card A := by
  have hL2 := h4.1
  set X := gerr q p D P S Z Y
  set N : ℝ := (Fintype.card A : ℝ)
  set C := 4 * Kw q p D ^ 2 * L
  have hXL2 : ∀ a, MemLp (X a) 2 P := memLp_gerr h D hL2
  have hXX : ∀ a a', Integrable (fun ω => X a ω * X a' ω) P := fun a a' =>
    (hXL2 a).integrable_mul (hXL2 a')
  have hsq : ∀ a, ∫ ω, X a ω ^ 2 ∂P ≤ C := fun a =>
    (gerr_sq_integral_le h D hL2 h2 h3 a).2.trans (by
      have := mul_le_mul_of_nonneg_left (hL a) (by positivity : (0 : ℝ) ≤ 4 * Kw q p D ^ 2)
      simpa [C, mul_assoc] using this)
  have hpair : ∀ a a', |∫ ω, X a ω * X a' ω ∂P| ≤ C := fun a a' => by
    refine (abs_integral_le_integral_abs).trans ?_
    have hb : ∀ ω, |X a ω * X a' ω| ≤ (X a ω ^ 2 + X a' ω ^ 2) / 2 := fun ω => by
      rw [abs_mul]
      nlinarith [sq_nonneg (|X a ω| - |X a' ω|), sq_abs (X a ω), sq_abs (X a' ω)]
    have hi2 := fun b => (gerr_sq_integral_le h D hL2 h2 h3 b).1
    calc ∫ ω, |X a ω * X a' ω| ∂P ≤ ∫ ω, (X a ω ^ 2 + X a' ω ^ 2) / 2 ∂P :=
          integral_mono (hXX a a').abs (((hi2 a).add (hi2 a')).div_const _) hb
      _ = ((∫ ω, X a ω ^ 2 ∂P) + ∫ ω, X a' ω ^ 2 ∂P) / 2 := by
          rw [integral_div, integral_add (hi2 a) (hi2 a')]
      _ ≤ C := by linarith [hsq a, hsq a']
  have hrow : ∀ a, ∑ a', ∫ ω, X a ω * X a' ω ∂P ≤ dA D * dR D * C := fun a => by
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hpair a a)
    rw [← Finset.sum_filter_add_sum_filter_not univ fun a' => ¬ Disjoint (D a) (D a')]
    have hzero : ∑ a' ∈ univ.filter (fun a' => ¬¬ Disjoint (D a) (D a')),
        ∫ ω, X a ω * X a' ω ∂P = 0 :=
      Finset.sum_eq_zero fun a' ha' => by
        simp only [not_not, mem_filter, mem_univ, true_and] at ha'
        exact lemma_A_1_b h D h2 h3 h4 ha'
    rw [hzero, add_zero]
    calc _ ≤ ∑ _a' ∈ univ.filter (fun a' => ¬ Disjoint (D a) (D a')), C :=
          sum_le_sum fun a' _ => (le_abs_self _).trans (hpair a a')
      _ = (univ.filter fun a' => ¬ Disjoint (D a) (D a')).card * C := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ dA D * dR D * C := by
          gcongr
          exact_mod_cast card_overlap_le D a
  have hexp : ∫ ω, (earlRV q p D S Z Y ω - gate (eOf P S Z Y)) ^ 2 ∂P =
      (1 / N) ^ 2 * ∑ a, ∑ a', ∫ ω, X a ω * X a' ω ∂P := by
    simp_rw [earlRV_sub_gate D P Y, mul_pow, sq, Finset.sum_mul_sum]
    rw [integral_const_mul, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun a' _ =>
      hXX a a']
    congr 1
    refine Finset.sum_congr rfl fun a _ => integral_finsetSum _ fun a' _ => hXX a a'
  rw [hexp]
  calc (1 / N) ^ 2 * ∑ a, ∑ a', ∫ ω, X a ω * X a' ω ∂P
      ≤ (1 / N) ^ 2 * ∑ _a : A, dA D * dR D * C := by
        gcongr with a; exact hrow a
    _ = C * dA D * dR D / N := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        rcases eq_or_ne N 0 with hN | hN
        · simp [hN]
        · field_simp
          rfl

end OneExperiment

/-! ### Theorem 3.3 -/

section Sequence

variable {R A : ℕ → Type*} [∀ n, Fintype (R n)] [∀ n, DecidableEq (R n)]
  [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Theorem 3.3 (consistency).** Consider a sequence of experiments, indexed by `n`, on one
probability space, with `q, p` fixed: graphs `D n`, indicators `S n, Z n` satisfying A1, and
outcomes `Y n` satisfying A2, A3 and A4 with `E[Y_a²] ≤ L` uniformly. If
`d_R d_A³ / N → 0`, then `τ̂_EARL - GATE → 0` in probability. -/
theorem earl_consistent {q p : ℝ} (D : ∀ n, A n → Finset (R n)) (S Z : ∀ n, Ω → R n → Bool)
    (Y : ∀ n, A n → Ω → ℝ) (h1 : ∀ n, Assumption1 q p P (S n) (Z n))
    (h2 : ∀ n, Assumption2 (D n) (eOf P (S n) (Z n) (Y n)))
    (h3 : ∀ n, Assumption3 (eOf P (S n) (Z n) (Y n)))
    (h4 : ∀ n, Assumption4 P (S n) (Z n) (Y n)) {L : ℝ}
    (hL : ∀ n a, ∫ ω, Y n a ω ^ 2 ∂P ≤ L)
    (hrate : Tendsto (fun n => (dR (D n) * dA (D n) ^ 3 : ℝ) / Fintype.card (A n)) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω => earlRV q p (D n) (S n) (Z n) (Y n) ω - gate (eOf P (S n) (Z n) (Y n)))
      atTop (fun _ => 0) := by
  -- fixed constants
  obtain ⟨hq0, -, hp0, hp1⟩ : 0 < q ∧ q < 1 ∧ 0 < p ∧ p < 1 := by
    rcases isEmpty_or_nonempty Ω with hΩ | hΩ
    · exact absurd (Set.univ_eq_empty_iff.mpr hΩ ▸ measure_univ (μ := P)) (by simp)
    · exact ⟨(h1 0).q_pos, (h1 0).q_lt_one, (h1 0).p_pos, (h1 0).p_lt_one⟩
  set c : ℝ := q * (p * (1 - p))
  have hc : 0 < c := mul_pos hq0 (mul_pos hp0 (by linarith))
  set T := fun n ω => earlRV q p (D n) (S n) (Z n) (Y n) ω - gate (eOf P (S n) (Z n) (Y n))
  -- the MSE bound, rewritten with the rate
  have hmse : ∀ n, ∫ ω, T n ω ^ 2 ∂P ≤
      4 * L / c ^ 2 * ((dR (D n) * dA (D n) ^ 3 : ℝ) / Fintype.card (A n)) := fun n => by
    refine (mse_earlRV_le (h1 n) (D n) (h2 n) (h3 n) (h4 n) (hL n)).trans_eq ?_
    simp only [Kw, c]
    field_simp
  have hT2 : ∀ n, MemLp (T n) 2 P := fun n => by
    have : T n = fun ω => (1 / (Fintype.card (A n) : ℝ)) *
        ∑ a, gerr q p (D n) P (S n) (Z n) (Y n) a ω :=
      funext (earlRV_sub_gate (D n) P (Y n))
    rw [this]
    exact (memLp_finsetSum _ fun a _ => memLp_gerr (h1 n) (D n) (h4 n).1 a).const_mul _
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  have hbound : ∀ n, P.real {ω | ε ≤ dist (T n ω) 0} ≤
      4 * L / c ^ 2 * ((dR (D n) * dA (D n) ^ 3 : ℝ) / Fintype.card (A n)) / ε ^ 2 := by
    intro n
    rw [le_div_iff₀ (by positivity), mul_comm]
    have hm := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ω => T n ω ^ 2)
      (ae_of_all _ fun ω => sq_nonneg _) (hT2 n).integrable_sq (ε ^ 2)
    refine le_trans ?_ (hm.trans (hmse n))
    refine mul_le_mul_of_nonneg_left
      (measureReal_mono (μ := P) (fun ω hω => ?_) (measure_ne_top P _)) (sq_nonneg ε)
    simp only [Set.mem_setOf_eq, Real.dist_eq, sub_zero] at hω ⊢
    rw [← sq_abs (T n ω)]
    exact pow_le_pow_left₀ hε.le hω 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun n => measureReal_nonneg) hbound
  have := (hrate.const_mul (4 * L / c ^ 2)).div_const (ε ^ 2)
  simpa using this

end Sequence

/-! ### Lemma A.4 -/

section Sparse

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Lemma A.4**, in the form its proof gives (Chebyshev). Let `η_π`, `π ∈ Q`, be square
integrable with `E[η_π²] ≤ B`, and let each `η_π` have a nonzero covariance with at most `κ` of
the `η_ρ`. Then for every `n > 0` and `t > 0`,
`P(|n⁻² ∑_π (η_π - E η_π)| > t √(|Q| κ B)/n²) ≤ 1/t²`, which is the statement
`n⁻² ∑_π (η_π - E η_π) = O_p(√(|Q| κ B)/n²)`. The strict inequality covers the degenerate case
`|Q| κ B = 0`, where the sum is almost surely `0`. -/
theorem lemma_A_4 {Q : Type*} [Fintype Q] {η : Q → Ω → ℝ} (hη : ∀ π, MemLp (η π) 2 P)
    {B : ℝ} (hB : ∀ π, ∫ ω, η π ω ^ 2 ∂P ≤ B) {κ : ℕ}
    (hκ : ∀ π, (univ.filter fun ρ => cov[η π, η ρ; P] ≠ 0).card ≤ κ) {n : ℝ} (hn : 0 < n)
    {t : ℝ} (ht : 0 < t) :
    P {ω | t * √((Fintype.card Q : ℝ) * κ * B) / n ^ 2 <
        |1 / n ^ 2 * ∑ π, (η π ω - ∫ ω', η π ω' ∂P)|} ≤ ENNReal.ofReal (1 / t ^ 2) := by
  set V := (Fintype.card Q : ℝ) * κ * B
  set X : Ω → ℝ := fun ω => 1 / n ^ 2 * ∑ π, η π ω
  have hX : MemLp X 2 P := (memLp_finsetSum _ fun π _ => hη π).const_mul _
  have hEX : ∫ ω, X ω ∂P = 1 / n ^ 2 * ∑ π, ∫ ω, η π ω ∂P := by
    rw [integral_const_mul, integral_finsetSum _ fun π _ => (hη π).integrable one_le_two]
  have hset : {ω | t * √V / n ^ 2 < |1 / n ^ 2 * ∑ π, (η π ω - ∫ ω', η π ω' ∂P)|} =
      {ω | t * √V / n ^ 2 < |X ω - ∫ ω, X ω ∂P|} := by
    ext ω
    simp only [Set.mem_setOf_eq, hEX, X, Finset.sum_sub_distrib, mul_sub]
  have hVar : ∀ π, Var[η π; P] ≤ B := fun π =>
    (variance_le_expectation_sq (hη π).aestronglyMeasurable).trans (by simpa using hB π)
  have hcov : ∀ π ρ, |cov[η π, η ρ; P]| ≤ B := fun π ρ => by
    have h1 := abs_covariance_le_sqrt_variance_mul (hη π) (hη ρ)
    nlinarith [sq_nonneg (√Var[η π; P] - √Var[η ρ; P]),
      Real.sq_sqrt (variance_nonneg (η π) P), Real.sq_sqrt (variance_nonneg (η ρ) P),
      hVar π, hVar ρ]
  have hrow : ∀ π, ∑ ρ, cov[η π, η ρ; P] ≤ κ * B := fun π => by
    have hB0 : 0 ≤ B := (integral_nonneg fun _ => sq_nonneg _).trans (hB π)
    rw [← Finset.sum_filter_add_sum_filter_not univ fun ρ => cov[η π, η ρ; P] ≠ 0]
    have h0 : ∑ ρ ∈ univ.filter (fun ρ => ¬ cov[η π, η ρ; P] ≠ 0), cov[η π, η ρ; P] = 0 :=
      Finset.sum_eq_zero fun ρ hρ => by simpa using hρ
    rw [h0, add_zero]
    calc _ ≤ ∑ _ρ ∈ univ.filter (fun ρ => cov[η π, η ρ; P] ≠ 0), B :=
          sum_le_sum fun ρ _ => (le_abs_self _).trans (hcov π ρ)
      _ = (univ.filter fun ρ => cov[η π, η ρ; P] ≠ 0).card * B := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ κ * B := by gcongr; exact_mod_cast hκ π
  have hVX : Var[X; P] ≤ V / n ^ 4 := by
    have : Var[X; P] = (1 / n ^ 2) ^ 2 * ∑ π, ∑ ρ, cov[η π, η ρ; P] := by
      rw [variance_const_mul, variance_fun_sum hη]
    rw [this]
    calc (1 / n ^ 2) ^ 2 * ∑ π, ∑ ρ, cov[η π, η ρ; P]
        ≤ (1 / n ^ 2) ^ 2 * ∑ _π : Q, (κ * B) := by gcongr with π; exact hrow π
      _ = V / n ^ 4 := by
          rw [sum_const, card_univ, nsmul_eq_mul]; simp only [V]; field_simp
  rw [hset]
  rcases lt_or_ge 0 V with hpos | hV0
  · have hc : 0 < t * √V / n ^ 2 := by positivity
    have hsub : {ω | t * √V / n ^ 2 < |X ω - ∫ ω, X ω ∂P|} ⊆
        {ω | t * √V / n ^ 2 ≤ |X ω - ∫ ω, X ω ∂P|} := fun _ hω => by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact hω.le
    refine (measure_mono hsub).trans
      ((meas_ge_le_variance_div_sq hX hc).trans (ENNReal.ofReal_le_ofReal ?_))
    rw [div_le_iff₀ (by positivity)]
    calc Var[X; P] ≤ V / n ^ 4 := hVX
      _ = 1 / t ^ 2 * (t * √V / n ^ 2) ^ 2 := by
          rw [div_pow, mul_pow, Real.sq_sqrt hpos.le]
          field_simp
  · have hvar0 : Var[X; P] = 0 := le_antisymm
      (hVX.trans (div_nonpos_of_nonpos_of_nonneg hV0 (by positivity))) (variance_nonneg _ _)
    have hev : evariance X P = 0 := by
      rw [← hX.ofReal_variance_eq, hvar0, ENNReal.ofReal_zero]
    have hconst := (evariance_eq_zero_iff hX.aemeasurable).1 hev
    have hnull : P {ω | t * √V / n ^ 2 < |X ω - ∫ ω, X ω ∂P|} = 0 := by
      rw [Real.sqrt_eq_zero'.2 hV0, mul_zero, zero_div]
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hconst)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      intro h
      rw [h, sub_self, abs_zero] at hω
      exact lt_irrefl _ hω
    rw [hnull]
    exact bot_le

end Sparse

end ExperimentLib.Kurennoy
