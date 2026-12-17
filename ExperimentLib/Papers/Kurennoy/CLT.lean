module

public import ExperimentLib.Papers.Kurennoy.Independence
public import ExperimentLib.Probability.CentralLimitTheorem.DependencyGraph

/-!
# Asymptotic normality of EARL (Theorem 3.4)

We follow the paper's proof. The unit errors `X_a = γ̂_a - γ_a` are centered (Remark 1), have
the overlap graph as a dependency graph (A2 and A4*, `isStrongDependencyGraph_gerr`), and have
moments bounded by Lemma A.3. The dependency-graph normal approximation (Ross 2011, Theorem 3.5;
here the Chen–Shao / Baldi–Rinott form proved in PaperLib) bounds the `1`-Wasserstein distance
between the law of `t_N = (τ̂_EARL - GATE)/√Var(τ̂_EARL)` and `N(0, 1)` (`earl_w1_le`). Along a
sequence of experiments with A5 and `d_R⁴ d_A¹⁰ = o(N)` the bound tends to `0`, so `t_N → N(0, 1)`
in distribution (`earl_asymptotically_normal`).

The constant differs from the paper's: the bound we use has `2 √(2/π) ≈ 1.60` where the paper,
quoting Ross, has `√(26/π) ≈ 2.88`. Either constant gives the theorem.

## Main results

* `earl_w1_le`: the finite-`N` Wasserstein bound.
* `earl_asymptotically_normal` (**Theorem 3.4**).

## References

* [kurennoy2026earl], Theorem 3.4 and its proof.
* [ross2011], Theorem 3.5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Topology Real BoundedContinuousFunction

namespace ExperimentLib.Kurennoy

open Bipartite (ind)
open ExperimentLib.Probability

set_option linter.unusedSectionVars false

section OneExperiment

variable {R A : Type*} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {q p : ℝ} {S Z : Ω → R → Bool}

lemma memLp_gerr_of_memLp (h : Assumption1 q p P S Z) (D : A → Finset R) {Y : A → Ω → ℝ}
    {k : ENNReal} (hY : ∀ a, MemLp (Y a) k P) (a : A) : MemLp (gerr q p D P S Z Y a) k P := by
  have hm : MemLp (fun ω => phi q p D a (cfg S Z ω) * Y a ω) k P :=
    (hY a).of_le_mul (c := Kw q p D)
      ((measurable_phi_cfg h D a).aestronglyMeasurable.mul (hY a).aestronglyMeasurable)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_phi_le h.q_pos h.p_pos h.p_lt_one D a _)
          (abs_nonneg _))
  exact hm.sub (memLp_const _)

/-- The unit errors are centered (Remark 1). -/
lemma integral_gerr (h : Assumption1 q p P S Z) (D : A → Finset R) {Y : A → Ω → ℝ}
    (hY : ∀ a, Integrable (Y a) P) (h2 : Assumption2 D (eOf P S Z Y))
    (h3 : Assumption3 (eOf P S Z Y)) (a : A) : ∫ ω, gerr q p D P S Z Y a ω ∂P = 0 := by
  have hI : Integrable (fun ω => phi q p D a (cfg S Z ω) * Y a ω) P :=
    h.integrable_comp_mul _ (hY a)
  simp only [gerr]
  rw [integral_sub hI (integrable_const _), remark_1 h D hY h2 h3 a, integral_const]
  simp

lemma card_A_ne_zero_of_variance_pos {D : A → Finset R} {Y : A → Ω → ℝ}
    (hV : 0 < variance (earlRV q p D S Z Y) P) : (Fintype.card A : ℝ) ≠ 0 := by
  intro h0
  have : earlRV q p D S Z Y = fun _ => 0 := by
    funext ω; simp [earlRV, earl, estC, h0]
  rw [this, show (fun _ : Ω => (0 : ℝ)) = 0 from rfl, variance_zero] at hV
  exact lt_irrefl _ hV

/-- `E[(∑_a (γ̂_a - γ_a))²] = N² Var(τ̂_EARL)`. -/
lemma integral_sum_gerr_sq (h : Assumption1 q p P S Z) (D : A → Finset R) {Y : A → Ω → ℝ}
    (hYm : ∀ a, Measurable (Y a)) (hL2 : ∀ a, MemLp (Y a) 2 P)
    (h2 : Assumption2 D (eOf P S Z Y)) (h3 : Assumption3 (eOf P S Z Y))
    (hN : (Fintype.card A : ℝ) ≠ 0) :
    ∫ ω, (∑ a, gerr q p D P S Z Y a ω) ^ 2 ∂P =
      (Fintype.card A : ℝ) ^ 2 * variance (earlRV q p D S Z Y) P := by
  have hY : ∀ a, Integrable (Y a) P := fun a => (hL2 a).integrable one_le_two
  have hsum : ∀ ω, ∑ a, gerr q p D P S Z Y a ω =
      (Fintype.card A : ℝ) * (earlRV q p D S Z Y ω - gate (eOf P S Z Y)) := fun ω => by
    rw [earlRV_sub_gate D P Y ω]; field_simp
  have hmeas : AEMeasurable (earlRV q p D S Z Y) P := by
    have : earlRV q p D S Z Y = fun ω => (1 / (Fintype.card A : ℝ)) *
        ∑ a, phi q p D a (cfg S Z ω) * Y a ω := rfl
    rw [this]
    exact (Finset.aemeasurable_fun_sum _ fun a _ =>
      ((measurable_phi_cfg h D a).mul (hYm a)).aemeasurable).const_mul _
  simp_rw [hsum, mul_pow]
  rw [integral_const_mul, variance_eq_integral hmeas, earl_unbiased h D hY h2 h3]

/-- The bound `max 1 (d_A d_R)` on the closed neighbourhoods of the overlap graph; the paper's
`D = d_R d_A` whenever the graph has an edge. -/
def degBound (D : A → Finset R) : ℕ := max 1 (dA D * dR D)

/-- **The finite-`N` Wasserstein bound behind Theorem 3.4.** Under A1, A2, A3 and A4*, with
measurable outcomes having finite fourth moments and `Var(τ̂_EARL) > 0`, the law of
`t = (τ̂_EARL - GATE)/√Var(τ̂_EARL)` satisfies, with `σ = N √Var(τ̂_EARL)` and
`D = max 1 (d_A d_R)`,
`W₁(t, N(0,1)) ≤ 2 √(2/π) D^{3/2} √(∑_a (2K_w)⁴ E[Y_a⁴]) / σ² + D² ∑_a (2K_w)³ E|Y_a|³ / σ³`.
This is the first display of the paper's proof, with Lemma A.3 substituted. -/
theorem earl_w1_le (h : Assumption1 q p P S Z) (D : A → Finset R) {Y : A → Ω → ℝ}
    (hYm : ∀ a, Measurable (Y a)) (hY4 : ∀ a, MemLp (Y a) 4 P)
    (h2 : Assumption2 D (eOf P S Z Y)) (h3 : Assumption3 (eOf P S Z Y))
    (h4 : Assumption4Star P S Z Y) (hV : 0 < variance (earlRV q p D S Z Y) P) :
    TauCeti.wassersteinEDist 1
        (P.map fun ω => (earlRV q p D S Z Y ω - gate (eOf P S Z Y)) /
          √(variance (earlRV q p D S Z Y) P)) (gaussianReal 0 1) ≤
      ENNReal.ofReal (2 * √(2 / π) * (degBound D : ℝ) ^ ((3 : ℝ) / 2) *
          √(∑ a, (2 * Kw q p D) ^ 4 * ∫ ω, Y a ω ^ 4 ∂P) /
            ((Fintype.card A : ℝ) * √(variance (earlRV q p D S Z Y) P)) ^ 2 +
        (degBound D : ℝ) ^ 2 * (∑ a, (2 * Kw q p D) ^ 3 * ∫ ω, |Y a ω| ^ 3 ∂P) /
            ((Fintype.card A : ℝ) * √(variance (earlRV q p D S Z Y) P)) ^ 3) := by
  set N : ℝ := (Fintype.card A : ℝ)
  set V := variance (earlRV q p D S Z Y) P
  have hN := card_A_ne_zero_of_variance_pos hV
  have hNpos : 0 < N := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hN)
  have hs : 0 < N * √V := mul_pos hNpos (Real.sqrt_pos.mpr hV)
  have hL2 : ∀ a, MemLp (Y a) 2 P := fun a => (hY4 a).mono_exponent (by norm_num)
  have hY1 : ∀ a, Integrable (Y a) P := fun a => (hL2 a).integrable one_le_two
  have hdep : DependencyGraph.IsDependencyGraph (overlapGraph D) P (gerr q p D P S Z Y) :=
    isStrongDependencyGraph_gerr h D hYm h2 h4
  have hD : ∀ a, ((DependencyGraph.dependencyNeighborhood (overlapGraph D) a).card : ℝ) ≤
      degBound D := fun a => by
    exact_mod_cast card_insert_neighborFinset_le D a
  have hvar : ∫ ω, (∑ a, gerr q p D P S Z Y a ω) ^ 2 ∂P = (N * √V) ^ 2 := by
    rw [integral_sum_gerr_sq h D hYm hL2 h2 h3 hN, mul_pow, Real.sq_sqrt hV.le]
  have hmain := wassersteinEDist_one_div_le hdep hD (memLp_gerr_of_memLp h D hY4)
    (integral_gerr h D hY1 h2 h3) hs hvar
  have hfun : (fun ω => (∑ a, gerr q p D P S Z Y a ω) / (N * √V)) =
      fun ω => (earlRV q p D S Z Y ω - gate (eOf P S Z Y)) / √V := by
    funext ω
    rw [earlRV_sub_gate D P Y ω]
    field_simp
    rfl
  rw [hfun] at hmain
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  have e4 : ∀ x : ℝ, |x| ^ 4 = x ^ 4 := fun x => Even.pow_abs ⟨2, rfl⟩ x
  have h4m : ∀ a, ∫ ω, gerr q p D P S Z Y a ω ^ 4 ∂P ≤ (2 * Kw q p D) ^ 4 * ∫ ω, Y a ω ^ 4 ∂P :=
    fun a => by
      have := (abs_gerr_pow_integral_le h D hY1 h2 h3 a (k := 4) (by norm_num)
        (by exact_mod_cast hY4 a)).2
      simpa only [e4] using this
  have h3m : ∀ a, ∫ ω, |gerr q p D P S Z Y a ω| ^ 3 ∂P ≤
      (2 * Kw q p D) ^ 3 * ∫ ω, |Y a ω| ^ 3 ∂P := fun a =>
    (abs_gerr_pow_integral_le h D hY1 h2 h3 a (k := 3) (by norm_num)
      ((hY4 a).mono_exponent (by norm_num))).2
  gcongr with a _ a _
  · exact h4m a
  · exact h3m a

/-- Real arithmetic behind the rate in Theorem 3.4: with `σ² ≥ N δ`, `∑ E[Y⁴] ≤ N L`,
`∑ E|Y|³ ≤ N (1 + L)` and `K = κ d_A`, both terms of the Wasserstein bound are at most a constant
times `x / √N`, where `x` dominates `D^{3/2} d_A²` and `D² d_A³`. -/
lemma rate_aux {c D a κ N δ σ L S3 S4 x : ℝ} (hc : 0 ≤ c) (hD : 0 ≤ D) (ha : 0 ≤ a)
    (hκ : 0 ≤ κ) (hN : 0 < N) (hδ : 0 < δ) (hσ : 0 < σ) (hσ2 : N * δ ≤ σ ^ 2) (hL : 0 ≤ L)
    (hS4L : S4 ≤ N * L) (hS3L : S3 ≤ N * (1 + L))
    (hx1 : D ^ ((3 : ℝ) / 2) * a ^ 2 ≤ x) (hx2 : D ^ 2 * a ^ 3 ≤ x) :
    c * D ^ ((3 : ℝ) / 2) * √((2 * (κ * a)) ^ 4 * S4) / σ ^ 2 +
        D ^ 2 * ((2 * (κ * a)) ^ 3 * S3) / σ ^ 3 ≤
      (4 * c * κ ^ 2 * √L / δ + 8 * κ ^ 3 * (1 + L) / (δ * √δ)) * (x / √N) := by
  have hsN := Real.sqrt_pos.mpr hN
  have hsδ := Real.sqrt_pos.mpr hδ
  have hNδ : 0 < N * δ := mul_pos hN hδ
  have hsqrt4 : √((2 * (κ * a)) ^ 4 * S4) ≤ 4 * κ ^ 2 * a ^ 2 * (√N * √L) := by
    rw [show (2 * (κ * a)) ^ 4 = ((2 * (κ * a)) ^ 2) ^ 2 by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _), ← Real.sqrt_mul hN.le]
    have := Real.sqrt_le_sqrt hS4L
    nlinarith [sq_nonneg (κ * a), Real.sqrt_nonneg S4]
  have hσ' : √N * √δ ≤ σ := by
    rw [← Real.sqrt_mul hN.le]
    calc √(N * δ) ≤ √(σ ^ 2) := Real.sqrt_le_sqrt hσ2
      _ = σ := Real.sqrt_sq hσ.le
  have hσ3 : N * δ * (√N * √δ) ≤ σ ^ 3 := by
    rw [pow_succ]
    exact mul_le_mul hσ2 hσ' (by positivity) (by positivity)
  have hD32 : 0 ≤ D ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hD _
  have hT1 : c * D ^ ((3 : ℝ) / 2) * √((2 * (κ * a)) ^ 4 * S4) / σ ^ 2 ≤
      4 * c * κ ^ 2 * √L / δ * (x / √N) := by
    calc c * D ^ ((3 : ℝ) / 2) * √((2 * (κ * a)) ^ 4 * S4) / σ ^ 2
        ≤ c * D ^ ((3 : ℝ) / 2) * (4 * κ ^ 2 * a ^ 2 * (√N * √L)) / (N * δ) := by
          gcongr
      _ = 4 * c * κ ^ 2 * √L / δ * (D ^ ((3 : ℝ) / 2) * a ^ 2 / √N) := by
          field_simp
          rw [Real.sq_sqrt hN.le]
          ring
      _ ≤ 4 * c * κ ^ 2 * √L / δ * (x / √N) := by gcongr
  have hT2 : D ^ 2 * ((2 * (κ * a)) ^ 3 * S3) / σ ^ 3 ≤
      8 * κ ^ 3 * (1 + L) / (δ * √δ) * (x / √N) := by
    have hnum : D ^ 2 * ((2 * (κ * a)) ^ 3 * S3) ≤ D ^ 2 * ((2 * (κ * a)) ^ 3 * (N * (1 + L))) :=
      by gcongr
    calc D ^ 2 * ((2 * (κ * a)) ^ 3 * S3) / σ ^ 3
        ≤ D ^ 2 * ((2 * (κ * a)) ^ 3 * (N * (1 + L))) / σ ^ 3 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ D ^ 2 * ((2 * (κ * a)) ^ 3 * (N * (1 + L))) / (N * δ * (√N * √δ)) := by
          gcongr
      _ = 8 * κ ^ 3 * (1 + L) / (δ * √δ) * (D ^ 2 * a ^ 3 / √N) := by
          field_simp
          ring
      _ ≤ 8 * κ ^ 3 * (1 + L) / (δ * √δ) * (x / √N) := by gcongr
  linarith

lemma one_le_dR_of_one_le_dA {D : A → Finset R} (h : 1 ≤ dA D) : 1 ≤ dR D := by
  rcases isEmpty_or_nonempty A with hA | hA
  · simp [dA, Finset.univ_eq_empty] at h
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup _ Finset.univ_nonempty fun a => (D a).card
  have hne : (D a).Nonempty := Finset.card_pos.mp (by rw [dA, ha] at h; exact h)
  obtain ⟨r, hr⟩ := hne
  refine le_trans ?_ (Finset.le_sup (f := fun r => (univ.filter fun a => r ∈ D a).card)
    (Finset.mem_univ r))
  exact Finset.card_pos.mpr ⟨a, by simp [hr]⟩

/-- `max(1, d_A d_R)² d_A³ ≤ d_A⁵ d_R²`: the rate in the bound is the paper's. -/
lemma degBound_sq_mul_le (D : A → Finset R) :
    degBound D ^ 2 * dA D ^ 3 ≤ dA D ^ 5 * dR D ^ 2 := by
  rcases Nat.eq_zero_or_pos (dA D) with h0 | hpos
  · simp [h0]
  · have h1 := one_le_dR_of_one_le_dA hpos
    have : degBound D = dA D * dR D := max_eq_right (Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero hpos.ne' (by omega)))
    rw [this]; ring_nf; rfl

lemma rpow_mul_le_degBound (D : A → Finset R) :
    (degBound D : ℝ) ^ ((3 : ℝ) / 2) * (dA D : ℝ) ^ 2 ≤ (degBound D : ℝ) ^ 2 * (dA D : ℝ) ^ 3 := by
  rcases Nat.eq_zero_or_pos (dA D) with h0 | hpos
  · simp [h0]
  · have hD1 : (1 : ℝ) ≤ degBound D := by exact_mod_cast le_max_left _ _
    have ha1 : (1 : ℝ) ≤ dA D := by exact_mod_cast hpos
    have h32 : (degBound D : ℝ) ^ ((3 : ℝ) / 2) ≤ (degBound D : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
    rw [Real.rpow_two] at h32
    have : (dA D : ℝ) ^ 2 ≤ (dA D : ℝ) ^ 3 := pow_le_pow_right₀ ha1 (by norm_num)
    exact mul_le_mul h32 this (by positivity) (by positivity)

lemma abs_pow_three_le (y : ℝ) : |y| ^ 3 ≤ 1 + y ^ 4 := by
  have h4 : y ^ 4 = |y| ^ 4 := (Even.pow_abs ⟨2, rfl⟩ y).symm
  rw [h4]
  rcases le_total |y| 1 with h | h
  · have : |y| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg y) h
    nlinarith [pow_nonneg (abs_nonneg y) 4]
  · have : |y| ^ 3 ≤ |y| ^ 4 := pow_le_pow_right₀ h (by norm_num)
    linarith

lemma measurable_earlRV (h : Assumption1 q p P S Z) (D : A → Finset R) {Y : A → Ω → ℝ}
    (hYm : ∀ a, Measurable (Y a)) : Measurable (earlRV q p D S Z Y) := by
  have : earlRV q p D S Z Y = fun ω => (1 / (Fintype.card A : ℝ)) *
      ∑ a, phi q p D a (cfg S Z ω) * Y a ω := rfl
  rw [this]
  exact (Finset.measurable_fun_sum _ fun a _ =>
    (measurable_phi_cfg h D a).mul (hYm a)).const_mul _

/-- The constant in the rate of Theorem 3.4, for `κ = 1/(q p (1-p))`, moment bound `L`, and
non-degeneracy constant `δ` (A5). -/
noncomputable def cltConst (q p L δ : ℝ) : ℝ :=
  4 * (2 * √(2 / π)) * (1 / (q * (p * (1 - p)))) ^ 2 * √L / δ +
    8 * (1 / (q * (p * (1 - p)))) ^ 3 * (1 + L) / (δ * √δ)

/-- **Theorem 3.4, finite-`N` form.** Under the hypotheses of `earl_w1_le`, with
`E[Y_a⁴] ≤ L` for every `a` and `δ < N Var(τ̂_EARL)` (A5 at this `N`),
`W₁(t, N(0,1)) ≤ C √(d_R⁴ d_A¹⁰ / N)` with `C = cltConst q p L δ`. -/
theorem earl_w1_le_rate (h : Assumption1 q p P S Z) (D : A → Finset R) {Y : A → Ω → ℝ}
    (hYm : ∀ a, Measurable (Y a)) (hY4 : ∀ a, MemLp (Y a) 4 P)
    (h2 : Assumption2 D (eOf P S Z Y)) (h3 : Assumption3 (eOf P S Z Y))
    (h4 : Assumption4Star P S Z Y) {L δ : ℝ} (hL : ∀ a, ∫ ω, Y a ω ^ 4 ∂P ≤ L) (hδ : 0 < δ)
    (hNV : δ < (Fintype.card A : ℝ) * variance (earlRV q p D S Z Y) P) :
    TauCeti.wassersteinEDist 1
        (P.map fun ω => (earlRV q p D S Z Y ω - gate (eOf P S Z Y)) /
          √(variance (earlRV q p D S Z Y) P)) (gaussianReal 0 1) ≤
      ENNReal.ofReal (cltConst q p L δ *
        √((dR D : ℝ) ^ 4 * (dA D : ℝ) ^ 10 / (Fintype.card A : ℝ))) := by
  set N : ℝ := (Fintype.card A : ℝ)
  set V := variance (earlRV q p D S Z Y) P
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hV : 0 < V := by
    by_contra hle
    replace hle := not_lt.mp hle
    have : N * V ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hN0 hle
    linarith
  have hN : 0 < N := by
    rcases hN0.lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_mul] at hNV; linarith
  refine (earl_w1_le h D hYm hY4 h2 h3 h4 hV).trans (ENNReal.ofReal_le_ofReal ?_)
  have hY3 : ∀ a, Integrable (fun ω => |Y a ω| ^ 3) P := fun a =>
    ((hY4 a).mono_exponent (by norm_num : (3 : ENNReal) ≤ 4)).integrable_norm_pow
      (by norm_num) |>.congr (ae_of_all _ fun ω => by simp)
  have hY4i : ∀ a, Integrable (fun ω => Y a ω ^ 4) P := fun a =>
    (hY4 a).integrable_norm_pow (by norm_num) |>.congr (ae_of_all _ fun ω => by
      simp [Even.pow_abs ⟨2, rfl⟩])
  have hL0 : 0 ≤ L := by
    rcases isEmpty_or_nonempty A with hA | ⟨⟨a⟩⟩
    · have : N = 0 := by simp [N]
      linarith
    · exact (integral_nonneg fun ω => by positivity).trans (hL a)
  have hm3 : ∀ a, ∫ ω, |Y a ω| ^ 3 ∂P ≤ 1 + L := fun a => by
    calc ∫ ω, |Y a ω| ^ 3 ∂P ≤ ∫ ω, (1 + Y a ω ^ 4) ∂P :=
          integral_mono (hY3 a) ((integrable_const 1).add (hY4i a))
            fun ω => abs_pow_three_le _
      _ = 1 + ∫ ω, Y a ω ^ 4 ∂P := by
          rw [integral_add (integrable_const 1) (hY4i a)]; simp
      _ ≤ 1 + L := by linarith [hL a]
  have hKw : Kw q p D = 1 / (q * (p * (1 - p))) * dA D := by rw [Kw]; ring
  simp_rw [← Finset.mul_sum, hKw]
  have hS4 : ∑ a, ∫ ω, Y a ω ^ 4 ∂P ≤ N * L := by
    calc _ ≤ ∑ _a : A, L := Finset.sum_le_sum fun a _ => hL a
      _ = N * L := by simp [N]
  have hS3 : ∑ a, ∫ ω, |Y a ω| ^ 3 ∂P ≤ N * (1 + L) := by
    calc _ ≤ ∑ _a : A, (1 + L) := Finset.sum_le_sum fun a _ => hm3 a
      _ = N * (1 + L) := by simp [N]; ring
  have hσ2 : N * δ ≤ (N * √V) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hV.le]; nlinarith
  have hpq : 0 < q * (p * (1 - p)) := mul_pos h.q_pos (mul_pos h.p_pos (by linarith [h.p_lt_one]))
  have hrate := rate_aux (c := 2 * √(2 / π)) (D := degBound D) (a := dA D)
    (κ := 1 / (q * (p * (1 - p)))) (S3 := ∑ a, ∫ ω, |Y a ω| ^ 3 ∂P)
    (x := (degBound D : ℝ) ^ 2 * (dA D : ℝ) ^ 3) (by positivity) (by positivity)
    (by positivity) (by positivity) hN hδ (mul_pos hN (Real.sqrt_pos.mpr hV)) hσ2 hL0
    hS4 hS3
    (rpow_mul_le_degBound D) le_rfl
  refine hrate.trans ?_
  rw [cltConst]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hx : ((degBound D : ℝ) ^ 2 * (dA D : ℝ) ^ 3) ^ 2 ≤ (dR D : ℝ) ^ 4 * (dA D : ℝ) ^ 10 := by
    have := degBound_sq_mul_le D
    have h' : ((degBound D ^ 2 * dA D ^ 3 : ℕ) : ℝ) ≤ ((dA D ^ 5 * dR D ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at h'
    calc _ ≤ ((dA D : ℝ) ^ 5 * (dR D : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h' 2
      _ = _ := by ring
  rw [Real.sqrt_div' _ hN0]
  gcongr
  calc (degBound D : ℝ) ^ 2 * (dA D : ℝ) ^ 3
      = √(((degBound D : ℝ) ^ 2 * (dA D : ℝ) ^ 3) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ _ := Real.sqrt_le_sqrt hx

end OneExperiment

section Asymptotic

/-- **Assumption A5 (asymptotic non-degeneracy).** Along a sequence of experiments with `N n`
analysis units and EARL variance `V n`, there is `δ > 0` with `N V > δ` for all large `n`. -/
def Assumption5 (N V : ℕ → ℝ) : Prop := ∃ δ > 0, ∀ᶠ n in atTop, δ < N n * V n

variable {R A Ω : ℕ → Type*} [∀ n, Fintype (R n)] [∀ n, DecidableEq (R n)]
  [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)] [∀ n, MeasurableSpace (Ω n)]

/-- **Theorem 3.4 (asymptotic normality of EARL).** Take a sequence of experiments, the `n`-th
on its own probability space, with fixed design probabilities `q, p` satisfying A1, measurable
outcomes with `E[Y_a⁴] ≤ L` uniformly, A2, A3, A4*, A5 (`δ < N Var(τ̂_EARL)` eventually), and
`d_R⁴ d_A¹⁰ / N → 0`. Then `t_n = (τ̂_EARL - GATE)/√Var(τ̂_EARL)` converges in distribution to
`N(0, 1)`: `E[f(t_n)] → E[f(Z)]` for every bounded continuous `f`. -/
theorem earl_asymptotically_normal (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    {q p : ℝ} {S Z : ∀ n, Ω n → R n → Bool} (D : ∀ n, A n → Finset (R n))
    {Y : ∀ n, A n → Ω n → ℝ} (h1 : ∀ n, Assumption1 q p (P n) (S n) (Z n))
    (hYm : ∀ n a, Measurable (Y n a)) (hY4 : ∀ n a, MemLp (Y n a) 4 (P n)) {L : ℝ}
    (hL : ∀ n a, ∫ ω, Y n a ω ^ 4 ∂(P n) ≤ L)
    (h2 : ∀ n, Assumption2 (D n) (eOf (P n) (S n) (Z n) (Y n)))
    (h3 : ∀ n, Assumption3 (eOf (P n) (S n) (Z n) (Y n)))
    (h4 : ∀ n, Assumption4Star (P n) (S n) (Z n) (Y n))
    (h5 : Assumption5 (fun n => (Fintype.card (A n) : ℝ))
      (fun n => variance (earlRV q p (D n) (S n) (Z n) (Y n)) (P n)))
    (hrate : Tendsto (fun n => (dR (D n) : ℝ) ^ 4 * (dA (D n) : ℝ) ^ 10 /
      (Fintype.card (A n) : ℝ)) atTop (𝓝 0)) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, f ((earlRV q p (D n) (S n) (Z n) (Y n) ω -
        gate (eOf (P n) (S n) (Z n) (Y n))) /
          √(variance (earlRV q p (D n) (S n) (Z n) (Y n)) (P n))) ∂(P n))
      atTop (𝓝 (∫ x, f x ∂(gaussianReal 0 1))) := by
  obtain ⟨δ, hδ, hev⟩ := h5
  set t : ∀ n, Ω n → ℝ := fun n ω => (earlRV q p (D n) (S n) (Z n) (Y n) ω -
    gate (eOf (P n) (S n) (Z n) (Y n))) /
      √(variance (earlRV q p (D n) (S n) (Z n) (Y n)) (P n)) with ht
  have htm : ∀ n, Measurable (t n) := fun n =>
    ((measurable_earlRV (h1 n) (D n) (hYm n)).sub_const _).div_const _
  let μs : ℕ → ProbabilityMeasure ℝ := fun n =>
    ⟨(P n).map (t n), inferInstance⟩
  let ν : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  have hW : Tendsto (fun n => TauCeti.wassersteinEDist 1 (μs n : Measure ℝ) (ν : Measure ℝ))
      atTop (𝓝 0) := by
    have hup : Tendsto (fun n => ENNReal.ofReal (cltConst q p L δ *
        √((dR (D n) : ℝ) ^ 4 * (dA (D n) : ℝ) ^ 10 / (Fintype.card (A n) : ℝ)))) atTop
        (𝓝 0) := by
      have := ((Real.continuous_sqrt.tendsto 0).comp hrate).const_mul (cltConst q p L δ)
      simpa using ENNReal.tendsto_ofReal this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hev] with n hn
    exact earl_w1_le_rate (h1 n) (D n) (hYm n) (hY4 n) (h2 n) (h3 n) (h4 n) (hL n) hδ hn
  have hμ := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_of_tendsto_wassersteinEDist_one hW)) f
  refine hμ.congr fun n => ?_
  change ∫ x, f x ∂((P n).map (t n)) = _
  rw [integral_map (htm n).aemeasurable f.continuous.aestronglyMeasurable]

end Asymptotic

end ExperimentLib.Kurennoy
