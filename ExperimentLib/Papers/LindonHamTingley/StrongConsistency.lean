module

public import Mathlib.Probability.StrongLaw
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Strong consistency of OLS and the sandwich meat (Proposition 5.3)

Lindon, Ham, Tingley and Bojinov (arXiv:2210.08589v5), Proposition 5.3, in the i.i.d. setting of
Section 5: observations `(wᵢ, yᵢ)` with regressors `wᵢ : ι → ℝ` (any finite index type, so any
number `k = p + d` of coefficients) and outcome `yᵢ`, pairwise independent and identically
distributed, and a coefficient `γ` with `E[w ε] = 0` for `ε = y − w'γ`. The proof is the paper's:
the strong law (Mathlib's `strong_law_ae_real`) for each entry of `(1/n)∑ wᵢwᵢ'` and
`(1/n)∑ wᵢyᵢ`, continuity of the matrix inverse at the invertible `Ω_W`, and an exact expansion
of the squared residuals `(εᵢ − wᵢ'(γ̂ₙ − γ))²` into sample means times polynomials in
`γ̂ₙ − γ`.

The moment hypotheses are entrywise: `w_j w_l`, `w_j y`, `ε² w_j w_l`, `ε w_m w_j w_l` and
`w_m w_{m'} w_j w_l` integrable. They follow from the paper's `E‖w‖⁴ < ∞`,
`E[|ε| ‖w‖³] < ∞` and the finiteness of `Σ = E[ε² ww']`, so the statements here are at least as
general as the printed ones. `Ω_W` is assumed invertible (the paper: positive definite).

## Main definitions

* `sampleAvg g Z n ω = (1/n) ∑_{i<n} g(Zᵢ(ω))`.
* `gramHat`, `crossHat`, `olsHat`: `Ω̂ₙ = (1/n)∑ wᵢwᵢ'`, `(1/n)∑ wᵢyᵢ`, `γ̂ₙ = Ω̂ₙ⁻¹ (1/n)∑ wᵢyᵢ`.
* `meatHat c`: `Σ̂ₙ = (n − c)⁻¹ ∑_{i<n} (yᵢ − wᵢ'γ̂ₙ)² wᵢwᵢ'` (the paper takes `c = p + d`).
* `gramPop`, `meatPop`: `Ω_W = E[ww']` and `Σ = E[ε² ww']`.

## Main results

* `ae_tendsto_olsHat`: `γ̂ₙ → γ` almost surely.
* `ae_tendsto_meatHat`: `Σ̂ₙ → Σ` almost surely, for every normalizer `n − c`.
* `ae_tendsto_sandwich`: `E Ω̂ₙ⁻¹ Σ̂ₙ Ω̂ₙ⁻¹ E' → E Ω_W⁻¹ Σ Ω_W⁻¹ E'` almost surely.

## References

* [Lindon, Ham, Tingley and Bojinov, arXiv:2210.08589]
* Etemadi's strong law, Mathlib `ProbabilityTheory.strong_law_ae_real`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Topology Matrix

namespace ExperimentLib
namespace LindonHamTingley
namespace StrongConsistency

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sample mean `(1/n) ∑_{i<n} g(Zᵢ)`. -/
noncomputable def sampleAvg (g : (ι → ℝ) × ℝ → ℝ) (Z : ℕ → Ω → (ι → ℝ) × ℝ) (n : ℕ) (ω : Ω) :
    ℝ :=
  (∑ i ∈ range n, g (Z i ω)) / n

/-- The residual `y − w'γ` of an observation `z = (w, y)`. -/
def resid (γ : ι → ℝ) (z : (ι → ℝ) × ℝ) : ℝ := z.2 - z.1 ⬝ᵥ γ

/-- The sample Gram matrix `Ω̂ₙ = (1/n) ∑_{i<n} wᵢwᵢ'`. -/
noncomputable def gramHat (Z : ℕ → Ω → (ι → ℝ) × ℝ) (n : ℕ) (ω : Ω) : Matrix ι ι ℝ :=
  Matrix.of fun j l => sampleAvg (fun z => z.1 j * z.1 l) Z n ω

/-- The sample cross moment `(1/n) ∑_{i<n} wᵢyᵢ`. -/
noncomputable def crossHat (Z : ℕ → Ω → (ι → ℝ) × ℝ) (n : ℕ) (ω : Ω) : ι → ℝ :=
  fun j => sampleAvg (fun z => z.1 j * z.2) Z n ω

/-- The OLS estimator `γ̂ₙ = Ω̂ₙ⁻¹ (1/n) ∑ wᵢyᵢ` (Lean's inverse is `0` at a singular matrix). -/
noncomputable def olsHat (Z : ℕ → Ω → (ι → ℝ) × ℝ) (n : ℕ) (ω : Ω) : ι → ℝ :=
  (gramHat Z n ω)⁻¹ *ᵥ crossHat Z n ω

/-- The sandwich meat `Σ̂ₙ = (n − c)⁻¹ ∑_{i<n} (yᵢ − wᵢ'γ̂ₙ)² wᵢwᵢ'`. -/
noncomputable def meatHat (c : ℝ) (Z : ℕ → Ω → (ι → ℝ) × ℝ) (n : ℕ) (ω : Ω) : Matrix ι ι ℝ :=
  Matrix.of fun j l =>
    (∑ i ∈ range n, resid (olsHat Z n ω) (Z i ω) ^ 2 * (Z i ω).1 j * (Z i ω).1 l) / (n - c)

variable (P) in
/-- `Ω_W = E[ww']`. -/
noncomputable def gramPop (Z : ℕ → Ω → (ι → ℝ) × ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun j l => ∫ ω, (Z 0 ω).1 j * (Z 0 ω).1 l ∂P

variable (P) in
/-- `Σ = E[ε² ww']` with `ε = y − w'γ`. -/
noncomputable def meatPop (γ : ι → ℝ) (Z : ℕ → Ω → (ι → ℝ) × ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun j l => ∫ ω, resid γ (Z 0 ω) ^ 2 * (Z 0 ω).1 j * (Z 0 ω).1 l ∂P

/-! ### Algebra of the squared residuals -/

omit [DecidableEq ι] in
/-- `(ε − w'δ)² w_j w_l = ε² w_j w_l − 2 ∑ₘ δₘ ε wₘ w_j w_l + ∑ₘ ∑ₘ' δₘ δₘ' wₘ wₘ' w_j w_l`. -/
lemma resid_add_sq_mul (γ δ : ι → ℝ) (z : (ι → ℝ) × ℝ) (j l : ι) :
    resid (γ + δ) z ^ 2 * z.1 j * z.1 l =
      resid γ z ^ 2 * z.1 j * z.1 l - 2 * ∑ m, δ m * (resid γ z * z.1 m * z.1 j * z.1 l) +
        ∑ m, ∑ m', δ m * δ m' * (z.1 m * z.1 m' * z.1 j * z.1 l) := by
  set S := ∑ m, z.1 m * δ m with hS
  have h : resid (γ + δ) z = resid γ z - S := by
    simp only [resid, dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib, hS]; ring
  have h1 : ∑ m, δ m * (resid γ z * z.1 m * z.1 j * z.1 l) =
      resid γ z * z.1 j * z.1 l * S := by
    rw [hS, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
  have h2 : ∑ m, ∑ m', δ m * δ m' * (z.1 m * z.1 m' * z.1 j * z.1 l) =
      z.1 j * z.1 l * S ^ 2 := by
    rw [hS, sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m' _ => by ring
  rw [h, h1, h2]; ring

omit [DecidableEq ι] in
/-- The expansion summed over the sample. -/
lemma sum_resid_add_sq_mul (γ δ : ι → ℝ) (z : ℕ → (ι → ℝ) × ℝ) (n : ℕ) (j l : ι) :
    ∑ i ∈ range n, resid (γ + δ) (z i) ^ 2 * (z i).1 j * (z i).1 l =
      ∑ i ∈ range n, resid γ (z i) ^ 2 * (z i).1 j * (z i).1 l -
        2 * ∑ m, δ m * ∑ i ∈ range n, resid γ (z i) * (z i).1 m * (z i).1 j * (z i).1 l +
        ∑ m, ∑ m', δ m * δ m' *
          ∑ i ∈ range n, (z i).1 m * (z i).1 m' * (z i).1 j * (z i).1 l := by
  simp_rw [resid_add_sq_mul γ δ, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  congr 2
  · rw [Finset.sum_comm]; simp only [Finset.mul_sum]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]; simp only [Finset.mul_sum]

/-- `Σ̂ₙ` in terms of sample means: for `n ≠ 0`,
`Σ̂ₙ(j, l) = (n/(n − c)) (Ā − 2 ∑ₘ δₘ B̄ₘ + ∑ₘ ∑ₘ' δₘ δₘ' C̄ₘₘ')` with `δ = γ̂ₙ − γ`. -/
lemma meatHat_eq (c : ℝ) (Z : ℕ → Ω → (ι → ℝ) × ℝ) (γ : ι → ℝ) {n : ℕ} (hn : n ≠ 0)
    (ω : Ω) (j l : ι) :
    meatHat c Z n ω j l = (n / (n - c)) *
      (sampleAvg (fun z => resid γ z ^ 2 * z.1 j * z.1 l) Z n ω -
        2 * ∑ m, (olsHat Z n ω - γ) m *
          sampleAvg (fun z => resid γ z * z.1 m * z.1 j * z.1 l) Z n ω +
        ∑ m, ∑ m', (olsHat Z n ω - γ) m * (olsHat Z n ω - γ) m' *
          sampleAvg (fun z => z.1 m * z.1 m' * z.1 j * z.1 l) Z n ω) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hsplit : olsHat Z n ω = γ + (olsHat Z n ω - γ) := by abel
  simp only [meatHat, Matrix.of_apply]
  rw [hsplit, sum_resid_add_sq_mul γ (olsHat Z n ω - γ) (fun i => Z i ω) n j l, ← hsplit]
  simp only [sampleAvg, mul_div_assoc', ← Finset.sum_div]
  rcases eq_or_ne ((n : ℝ) - c) 0 with hc | hc
  · simp [hc]
  · field_simp

/-! ### The strong law for sample means -/

section IID

variable {Z : ℕ → Ω → (ι → ℝ) × ℝ}
  (hind : Pairwise fun i j => IndepFun (Z i) (Z j) P)
  (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
include hind hident

omit [Fintype ι] [DecidableEq ι] in
/-- The strong law for `g(Zᵢ)`. -/
lemma ae_tendsto_sampleAvg {g : (ι → ℝ) × ℝ → ℝ} (hg : Measurable g)
    (hint : Integrable (fun ω => g (Z 0 ω)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => sampleAvg g Z n ω) atTop (𝓝 (∫ ω, g (Z 0 ω) ∂P)) :=
  strong_law_ae_real (fun i ω => g (Z i ω)) hint
    (fun _ _ hij => (hind hij).comp hg hg) (fun i => (hident i).comp hg)

omit [DecidableEq ι] in
/-- `Ω̂ₙ → Ω_W` almost surely. -/
lemma ae_tendsto_gramHat (hww : ∀ j l, Integrable (fun ω => (Z 0 ω).1 j * (Z 0 ω).1 l) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => gramHat Z n ω) atTop (𝓝 (gramPop P Z)) := by
  have h : ∀ᵐ ω ∂P, ∀ j l, Tendsto (fun n => sampleAvg (fun z => z.1 j * z.1 l) Z n ω) atTop
      (𝓝 (∫ ω, (Z 0 ω).1 j * (Z 0 ω).1 l ∂P)) :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun l =>
      ae_tendsto_sampleAvg hind hident (by fun_prop) (hww j l)
  filter_upwards [h] with ω hω
  exact tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun l => hω j l

omit [DecidableEq ι] in
/-- `(1/n)∑ wᵢyᵢ → E[wy]` almost surely. -/
lemma ae_tendsto_crossHat (hwy : ∀ j, Integrable (fun ω => (Z 0 ω).1 j * (Z 0 ω).2) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => crossHat Z n ω) atTop
      (𝓝 fun j => ∫ ω, (Z 0 ω).1 j * (Z 0 ω).2 ∂P) := by
  have h : ∀ᵐ ω ∂P, ∀ j, Tendsto (fun n => sampleAvg (fun z => z.1 j * z.2) Z n ω) atTop
      (𝓝 (∫ ω, (Z 0 ω).1 j * (Z 0 ω).2 ∂P)) :=
    ae_all_iff.2 fun j => ae_tendsto_sampleAvg hind hident (by fun_prop) (hwy j)
  filter_upwards [h] with ω hω
  exact tendsto_pi_nhds.2 hω

/-- **Proposition 5.3, OLS.** For i.i.d. `(wᵢ, yᵢ)` with integrable `ww'` and `wy`, invertible
`Ω_W = E[ww']`, and `E[w(y − w'γ)] = 0`, the OLS estimator is strongly consistent:
`γ̂ₙ → γ` almost surely. -/
theorem ae_tendsto_olsHat
    (hww : ∀ j l, Integrable (fun ω => (Z 0 ω).1 j * (Z 0 ω).1 l) P)
    (hwy : ∀ j, Integrable (fun ω => (Z 0 ω).1 j * (Z 0 ω).2) P)
    (hdet : (gramPop P Z).det ≠ 0) {γ : ι → ℝ}
    (horth : ∀ j, ∫ ω, (Z 0 ω).1 j * resid γ (Z 0 ω) ∂P = 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n => olsHat Z n ω) atTop (𝓝 γ) := by
  -- The normal equations: `E[wy] = Ω_W γ`.
  have hnormal : (fun j => ∫ ω, (Z 0 ω).1 j * (Z 0 ω).2 ∂P) = gramPop P Z *ᵥ γ := by
    funext j
    have h := horth j
    have hexp : (fun ω => (Z 0 ω).1 j * resid γ (Z 0 ω)) = fun ω =>
        (Z 0 ω).1 j * (Z 0 ω).2 - ∑ l, (Z 0 ω).1 j * (Z 0 ω).1 l * γ l := by
      funext ω
      simp only [resid, dotProduct, mul_sub, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [hexp, integral_sub (hwy j) (integrable_finsetSum _ fun l _ => (hww j l).mul_const _),
      integral_finsetSum _ fun l _ => (hww j l).mul_const _, sub_eq_zero] at h
    rw [h]
    simp only [mulVec, dotProduct, gramPop, Matrix.of_apply, integral_mul_const]
  have hinv : ContinuousAt Inv.inv (gramPop P Z) :=
    continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt (Units.mk0 _ hdet))
  have hlim : (gramPop P Z)⁻¹ *ᵥ (fun j => ∫ ω, (Z 0 ω).1 j * (Z 0 ω).2 ∂P) = γ := by
    rw [hnormal, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), one_mulVec]
  filter_upwards [ae_tendsto_gramHat hind hident hww, ae_tendsto_crossHat hind hident hwy]
    with ω hG hC
  have h := ((continuous_fst.matrix_mulVec continuous_snd).tendsto
    ((gramPop P Z)⁻¹, fun j => ∫ ω, (Z 0 ω).1 j * (Z 0 ω).2 ∂P)).comp
    ((hinv.tendsto.comp hG).prodMk_nhds hC)
  rw [hlim] at h
  exact h

/-- **Proposition 5.3, sandwich meat.** Under the hypotheses of `ae_tendsto_olsHat` and the
moment conditions `ε² w_j w_l`, `ε wₘ w_j w_l`, `wₘ wₘ' w_j w_l` integrable (implied by the
paper's `E‖w‖⁴ < ∞`, `E[|ε| ‖w‖³] < ∞` and `Σ` finite), `Σ̂ₙ → Σ = E[ε² ww']` almost surely,
for every normalizer `n − c` (the paper's `c = p + d`, or `c = 0` as in its proof). -/
theorem ae_tendsto_meatHat
    (hww : ∀ j l, Integrable (fun ω => (Z 0 ω).1 j * (Z 0 ω).1 l) P)
    (hwy : ∀ j, Integrable (fun ω => (Z 0 ω).1 j * (Z 0 ω).2) P)
    (hdet : (gramPop P Z).det ≠ 0) {γ : ι → ℝ}
    (horth : ∀ j, ∫ ω, (Z 0 ω).1 j * resid γ (Z 0 ω) ∂P = 0)
    (hεww : ∀ j l, Integrable (fun ω => resid γ (Z 0 ω) ^ 2 * (Z 0 ω).1 j * (Z 0 ω).1 l) P)
    (hεwww : ∀ m j l,
      Integrable (fun ω => resid γ (Z 0 ω) * (Z 0 ω).1 m * (Z 0 ω).1 j * (Z 0 ω).1 l) P)
    (hwwww : ∀ m m' j l,
      Integrable (fun ω => (Z 0 ω).1 m * (Z 0 ω).1 m' * (Z 0 ω).1 j * (Z 0 ω).1 l) P)
    (c : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n => meatHat c Z n ω) atTop (𝓝 (meatPop P γ Z)) := by
  have hmeas_resid : Measurable (resid γ) := by unfold resid dotProduct; fun_prop
  have hA : ∀ᵐ ω ∂P, ∀ j l, Tendsto
      (fun n => sampleAvg (fun z => resid γ z ^ 2 * z.1 j * z.1 l) Z n ω) atTop
      (𝓝 (∫ ω, resid γ (Z 0 ω) ^ 2 * (Z 0 ω).1 j * (Z 0 ω).1 l ∂P)) :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun l =>
      ae_tendsto_sampleAvg hind hident (by fun_prop) (hεww j l)
  have hB : ∀ᵐ ω ∂P, ∀ m j l, Tendsto
      (fun n => sampleAvg (fun z => resid γ z * z.1 m * z.1 j * z.1 l) Z n ω) atTop
      (𝓝 (∫ ω, resid γ (Z 0 ω) * (Z 0 ω).1 m * (Z 0 ω).1 j * (Z 0 ω).1 l ∂P)) :=
    ae_all_iff.2 fun m => ae_all_iff.2 fun j => ae_all_iff.2 fun l =>
      ae_tendsto_sampleAvg hind hident (by fun_prop) (hεwww m j l)
  have hC : ∀ᵐ ω ∂P, ∀ m m' j l, Tendsto
      (fun n => sampleAvg (fun z => z.1 m * z.1 m' * z.1 j * z.1 l) Z n ω) atTop
      (𝓝 (∫ ω, (Z 0 ω).1 m * (Z 0 ω).1 m' * (Z 0 ω).1 j * (Z 0 ω).1 l ∂P)) :=
    ae_all_iff.2 fun m => ae_all_iff.2 fun m' => ae_all_iff.2 fun j => ae_all_iff.2 fun l =>
      ae_tendsto_sampleAvg hind hident (by fun_prop) (hwwww m m' j l)
  have hratio : Tendsto (fun n : ℕ => (n : ℝ) / (n - c)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun n : ℕ => (1 - c * (n : ℝ)⁻¹)⁻¹) atTop (𝓝 (1 - c * 0)⁻¹) :=
      ((tendsto_const_nhds.sub (tendsto_const_nhds.mul h0))).inv₀ (by simp)
    simp only [mul_zero, sub_zero, inv_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop ⌈|c|⌉₊] with n hn
    have hn' : (|c| : ℝ) < n := (Nat.le_ceil _).trans_lt (by exact_mod_cast hn)
    have hpos : (0 : ℝ) < n := (abs_nonneg c).trans_lt hn'
    have hsub : (n : ℝ) - c ≠ 0 := by
      have := le_abs_self c; linarith
    field_simp
  filter_upwards [ae_tendsto_olsHat hind hident hww hwy hdet horth, hA, hB, hC]
    with ω hγ hAω hBω hCω
  have hδ : Tendsto (fun n => olsHat Z n ω - γ) atTop (𝓝 0) := by
    simpa using hγ.sub_const γ
  have hδm : ∀ m, Tendsto (fun n => (olsHat Z n ω - γ) m) atTop (𝓝 0) := fun m =>
    (continuous_apply m).tendsto 0 |>.comp hδ
  refine tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun l => ?_
  have h2 := tendsto_finsetSum (Finset.univ : Finset ι) fun m _ => (hδm m).mul (hBω m j l)
  have h3 := tendsto_finsetSum (Finset.univ : Finset ι) fun m _ =>
    tendsto_finsetSum (Finset.univ : Finset ι) fun m' _ =>
      ((hδm m).mul (hδm m')).mul (hCω m m' j l)
  have hlim := hratio.mul (((hAω j l).sub (h2.const_mul 2)).add h3)
  simp only [zero_mul, Finset.sum_const_zero, mul_zero, sub_zero, add_zero, one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [meatHat_eq c Z γ hn ω j l]

/-- **Proposition 5.3, sandwich.** For any matrix `E` of linear hypotheses,
`Σ̂_E = E Ω̂ₙ⁻¹ Σ̂ₙ Ω̂ₙ⁻¹ E' → E Ω_W⁻¹ Σ Ω_W⁻¹ E' = Σ_E` almost surely. -/
theorem ae_tendsto_sandwich {κ : Type*} [Fintype κ] (E : Matrix κ ι ℝ)
    (hww : ∀ j l, Integrable (fun ω => (Z 0 ω).1 j * (Z 0 ω).1 l) P)
    (hwy : ∀ j, Integrable (fun ω => (Z 0 ω).1 j * (Z 0 ω).2) P)
    (hdet : (gramPop P Z).det ≠ 0) {γ : ι → ℝ}
    (horth : ∀ j, ∫ ω, (Z 0 ω).1 j * resid γ (Z 0 ω) ∂P = 0)
    (hεww : ∀ j l, Integrable (fun ω => resid γ (Z 0 ω) ^ 2 * (Z 0 ω).1 j * (Z 0 ω).1 l) P)
    (hεwww : ∀ m j l,
      Integrable (fun ω => resid γ (Z 0 ω) * (Z 0 ω).1 m * (Z 0 ω).1 j * (Z 0 ω).1 l) P)
    (hwwww : ∀ m m' j l,
      Integrable (fun ω => (Z 0 ω).1 m * (Z 0 ω).1 m' * (Z 0 ω).1 j * (Z 0 ω).1 l) P)
    (c : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n => E * (gramHat Z n ω)⁻¹ * meatHat c Z n ω * (gramHat Z n ω)⁻¹ * Eᵀ)
      atTop (𝓝 (E * (gramPop P Z)⁻¹ * meatPop P γ Z * (gramPop P Z)⁻¹ * Eᵀ)) := by
  have hinv : ContinuousAt Inv.inv (gramPop P Z) :=
    continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt (Units.mk0 _ hdet))
  filter_upwards [ae_tendsto_gramHat hind hident hww,
    ae_tendsto_meatHat hind hident hww hwy hdet horth hεww hεwww hwwww c] with ω hG hM
  have hGi : Tendsto (fun n => (gramHat Z n ω)⁻¹) atTop (𝓝 (gramPop P Z)⁻¹) :=
    hinv.tendsto.comp hG
  have c1 : Continuous fun p : Matrix ι ι ℝ × Matrix ι ι ℝ => E * p.1 :=
    continuous_const.matrix_mul continuous_fst
  have c2 : Continuous fun p : Matrix ι ι ℝ × Matrix ι ι ℝ => E * p.1 * p.2 :=
    c1.matrix_mul continuous_snd
  have c3 : Continuous fun p : Matrix ι ι ℝ × Matrix ι ι ℝ => E * p.1 * p.2 * p.1 :=
    c2.matrix_mul continuous_fst
  have hcont : Continuous fun p : Matrix ι ι ℝ × Matrix ι ι ℝ => E * p.1 * p.2 * p.1 * Eᵀ :=
    c3.matrix_mul continuous_const
  have h := (hcont.tendsto ((gramPop P Z)⁻¹, meatPop P γ Z)).comp (hGi.prodMk_nhds hM)
  exact h

end IID

end StrongConsistency
end LindonHamTingley
end ExperimentLib
