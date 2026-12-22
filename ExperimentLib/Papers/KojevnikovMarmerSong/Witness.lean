/-
Kojevnikov, Marmer & Song (2021), arXiv:1903.01059v6: non-vacuity witnesses.
-/
module

public import ExperimentLib.Papers.KojevnikovMarmerSong.CLT
public import ExperimentLib.Papers.KojevnikovMarmerSong.LLN
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Constructions.Pi
public import ExperimentLib.Probability.FairCoin
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Witnesses

* `isPsiDependent_of_iIndepFun`: independent variables are ψ-dependent with `θ ≡ 0` for any
  distance that vanishes on the diagonal (KMS Section 2.2's first example, in the unconditional
  case).
* `rademacher_clt`: an i.i.d. Rademacher array on `n + 1` nodes pairwise at distance 2
  satisfies every hypothesis of `clt_of_raw` jointly, so the CLT statement is not vacuous; the
  conclusion is the classical CLT for Rademacher sums. `WitnessApplied.clt_model` applies `clt`
  itself to the same array.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Filter Topology
open scoped ENNReal

namespace ExperimentLib
namespace KMS
namespace Witness

section Indep

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι]
  [DecidableEq ι]

omit [Fintype ι] in
/-- A function that is Lipschitz in the coordinates of `A` depends only on them. -/
lemma LipOn.eq_restrict {A : Finset ι} {L : ℝ} {f : (ι → ℝ) → ℝ} (hf : LipOn A L f) (x : ι → ℝ) :
    f x = f (fun i ↦ if i ∈ A then x i else 0) := by
  have := hf x (fun i ↦ if i ∈ A then x i else 0)
  have h0 : ∑ a ∈ A, |x a - (if a ∈ A then x a else 0)| = 0 :=
    sum_eq_zero fun a ha ↦ by simp [ha]
  rw [h0, mul_zero] at this
  exact sub_eq_zero.mp (abs_nonpos_iff.mp this)

omit [IsProbabilityMeasure P] in
/-- **Independence ⇒ ψ-dependence with `θ ≡ 0`.** -/
theorem isPsiDependent_of_iIndepFun {Y : ι → Ω → ℝ} (hind : iIndepFun Y P)
    (hmeas : ∀ i, Measurable (Y i)) {d : ι → ι → ℕ} (hd : ∀ i, d i i = 0) (C : ℝ) :
    IsPsiDependent P Y d (fun _ ↦ 0) C := by
  intro A B s hs hAB f g Mf Lf Mg Lg _ hfL _ hgL
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    have := hAB i hiA i hiB
    rw [hd] at this; omega
  have hI := hind.indepFun_finset A B hdisj hmeas
  let fA : (A → ℝ) → ℝ := fun z ↦ f (fun i ↦ if h : i ∈ A then z ⟨i, h⟩ else 0)
  let gB : (B → ℝ) → ℝ := fun z ↦ g (fun i ↦ if h : i ∈ B then z ⟨i, h⟩ else 0)
  have hfc : Continuous f := hfL.continuous
  have hgc : Continuous g := hgL.continuous
  have hfA : Measurable fA := (hfc.comp (continuous_pi fun i ↦ by
    by_cases h : i ∈ A
    · simp only [h, dite_true]; exact continuous_apply _
    · simp only [h, dite_false]; exact continuous_const)).measurable
  have hgB : Measurable gB := (hgc.comp (continuous_pi fun i ↦ by
    by_cases h : i ∈ B
    · simp only [h, dite_true]; exact continuous_apply _
    · simp only [h, dite_false]; exact continuous_const)).measurable
  have eF : (fun ω ↦ f (fun i ↦ Y i ω)) = fun ω ↦ fA (fun i : A ↦ Y i ω) := by
    ext ω; rw [LipOn.eq_restrict hfL]; simp only [fA, dite_eq_ite]
  have eG : (fun ω ↦ g (fun i ↦ Y i ω)) = fun ω ↦ gB (fun i : B ↦ Y i ω) := by
    ext ω; rw [LipOn.eq_restrict hgL]; simp only [gB, dite_eq_ite]
  have hmA : Measurable fun ω (i : A) ↦ Y i ω := measurable_pi_iff.mpr fun i ↦ hmeas i
  have hmB : Measurable fun ω (i : B) ↦ Y i ω := measurable_pi_iff.mpr fun i ↦ hmeas i
  have hcomp := hI.comp hfA hgB
  have hmul := hcomp.integral_mul_eq_mul_integral (hfA.comp hmA).aestronglyMeasurable
    (hgB.comp hmB).aestronglyMeasurable
  unfold pcov
  rw [eF, eG]
  have : ∫ ω, fA (fun i : A ↦ Y i ω) * gB (fun i : B ↦ Y i ω) ∂P =
      (∫ ω, fA (fun i : A ↦ Y i ω) ∂P) * ∫ ω, gB (fun i : B ↦ Y i ω) ∂P := hmul
  rw [this, sub_self, abs_zero, mul_zero]

omit [IsProbabilityMeasure P] [DecidableEq ι] [Fintype ι] in
/-- A Lipschitz bound on a nonempty coordinate set forces a nonnegative constant. -/
lemma LipOn.nonneg_of_nonempty {A : Finset ι} {L : ℝ} {f : (ι → ℝ) → ℝ} (hf : LipOn A L f)
    (hA : A.Nonempty) : 0 ≤ L := by
  classical
  obtain ⟨a, ha⟩ := hA
  by_contra hL
  push Not at hL
  have h := hf 0 (fun i ↦ if i = a then 1 else 0)
  have hpos : 0 < ∑ b ∈ A, |(0 : ι → ℝ) b - (if b = a then 1 else 0)| := by
    rw [← Finset.add_sum_erase _ _ ha]
    have : 0 ≤ ∑ b ∈ A.erase a, |(0 : ι → ℝ) b - (if b = a then 1 else 0)| :=
      sum_nonneg fun _ _ ↦ abs_nonneg _
    have h1 : |(0 : ι → ℝ) a - (if a = a then 1 else 0)| = 1 := by simp
    rw [h1]
    linarith
  have := mul_neg_of_neg_of_pos hL hpos
  linarith [abs_nonneg (f 0 - f (fun i ↦ if i = a then 1 else 0))]

omit [IsProbabilityMeasure P] [DecidableEq ι] [Fintype ι] in
/-- **KMS Lemma 2.1** (scalar, unconditional): rescaling by deterministic weights `|cᵢ| ≤ 1`
preserves ψ-dependence with the same coefficients. -/
theorem isPsiDependent_smul {Y : ι → Ω → ℝ} {d : ι → ι → ℕ} {θ : ℕ → ℝ} {C : ℝ}
    (hψ : IsPsiDependent P Y d θ C) (c : ι → ℝ) (hc : ∀ i, |c i| ≤ 1) :
    IsPsiDependent P (fun i ω ↦ c i * Y i ω) d θ C := by
  intro A B s hs hAB f g Mf Lf Mg Lg hf hfL hg hgL
  have lip : ∀ (D : Finset ι) (L : ℝ) (h : (ι → ℝ) → ℝ), LipOn D L h →
      LipOn D L (fun x ↦ h (fun i ↦ c i * x i)) := by
    intro D L h hL x y
    have hxy := hL (fun i ↦ c i * x i) (fun i ↦ c i * y i)
    rcases D.eq_empty_or_nonempty with hD | hD
    · simpa [hD] using hxy
    refine hxy.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ ↦ ?_)
      (LipOn.nonneg_of_nonempty hL hD))
    rw [← mul_sub, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hc a)
  exact hψ A B s hs hAB (fun x ↦ f (fun i ↦ c i * x i)) (fun x ↦ g (fun i ↦ c i * x i)) Mf Lf Mg Lg
    (fun x ↦ hf _) (lip A Lf f hfL) (fun x ↦ hg _) (lip B Lg g hgL)

end Indep

section Rademacher

open ExperimentLib.Probability (fairCoin integral_fairCoin)

@[deprecated (since := "2026-12-13")] alias coin := ExperimentLib.Probability.fairCoin

/-- `±1` from a coin flip. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- The product of `n + 1` fair coins. -/
def coins (n : ℕ) : Measure (Fin (n + 1) → Bool) := Measure.pi fun _ ↦ fairCoin

instance (n : ℕ) : IsProbabilityMeasure (coins n) := by unfold coins; infer_instance

/-- The Rademacher array `Y n i ω = ±1`. -/
def rad (n : ℕ) (i : Fin (n + 1)) (ω : Fin (n + 1) → Bool) : ℝ := sgn (ω i)

/-- Isolated nodes: distance `0` on the diagonal and `2` elsewhere. -/
def isoDist (n : ℕ) (i j : Fin (n + 1)) : ℕ := if i = j then 0 else 2

lemma rad_meas (n : ℕ) (i : Fin (n + 1)) : Measurable (rad n i) := measurable_of_finite _

lemma rad_indep (n : ℕ) : iIndepFun (rad n) (coins n) :=
  (iIndepFun_pi (μ := fun _ : Fin (n + 1) ↦ fairCoin) (X := fun _ ↦ id)
    fun _ ↦ aemeasurable_id).comp (fun _ ↦ sgn) (fun _ ↦ measurable_of_finite sgn)

lemma abs_rad (n : ℕ) (i ω) : |rad n i ω| = 1 := by
  unfold rad sgn; cases ω i <;> norm_num

lemma rad_mul_self (n : ℕ) (i ω) : rad n i ω * rad n i ω = 1 := by
  unfold rad sgn; cases ω i <;> norm_num

lemma rad_mean (n : ℕ) (i : Fin (n + 1)) : ∫ ω, rad n i ω ∂coins n = 0 := by
  have h0 : ∫ b, sgn b ∂fairCoin = 0 := by
    rw [integral_fairCoin]; simp [sgn]
  have hmp := (measurePreserving_eval (fun _ : Fin (n + 1) ↦ fairCoin) i).map_eq
  rwa [← hmp, integral_map (measurable_pi_apply i).aemeasurable
    (measurable_of_finite sgn).aestronglyMeasurable] at h0

lemma rad_moment (n : ℕ) : MomentBound (coins n) (rad n) 5 1 where
  meas := rad_meas n
  int i := by simp only [abs_rad, one_rpow]; exact integrable_const _
  bound i := by simp [abs_rad]

lemma rad_var (n : ℕ) :
    ∫ ω, (∑ i, rad n i ω) ^ 2 ∂coins n = sqrt ((n + 1 : ℕ) : ℝ) ^ 2 := by
  rw [sq_sqrt (Nat.cast_nonneg _)]
  have hint : ∀ i j, Integrable (fun ω ↦ rad n i ω * rad n j ω) (coins n) := fun i j ↦
    Integrable.of_bound ((rad_meas n i).mul (rad_meas n j)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by simp [abs_rad])
  have hpair : ∀ i j, ∫ ω, rad n i ω * rad n j ω ∂coins n = if i = j then 1 else 0 := by
    intro i j
    split_ifs with h
    · subst h; simp [rad_mul_self]
    · have := ((rad_indep n).indepFun h).integral_mul_eq_mul_integral
        (rad_meas n i).aestronglyMeasurable (rad_meas n j).aestronglyMeasurable
      simpa [rad_mean] using this
  simp_rw [sq, sum_mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ integrable_sum_apply' _ fun j _ ↦ hint i j]
  simp_rw [integral_finsetSum _ fun j _ ↦ hint _ j, hpair]
  simp

lemma ball_isoDist (n : ℕ) (i : Fin (n + 1)) : ball (isoDist n) 1 i = {i} := by
  ext j
  simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  unfold isoDist
  by_cases h : i = j
  · subst h; simp
  · rw [ite_eq_right h]; simp [Ne.symm h]

lemma zero_rpow_pos {a : ℝ} (ha : 0 < a) : (0 : ℝ) ^ a = 0 := zero_rpow ha.ne'

lemma sumTriple_iso (n : ℕ) :
    sumTriple 0 1 5 (fun _ ↦ 0) (isoDist n) 1 = 4 * ((n + 1 : ℕ) : ℝ) := by
  simp only [sumTriple, ball_isoDist, sum_singleton, rho3', rho3, dist3, isoDist, ite_true,
    min_self]
  simp; ring

lemma sumQuad_iso (n : ℕ) :
    sumQuad 0 1 5 (fun _ ↦ 0) (isoDist n) 1 = 14 * ((n + 1 : ℕ) : ℝ) := by
  have h : ∀ i k : Fin (n + 1), rho4 0 1 5 (fun _ ↦ 0) (dist4 (isoDist n) i i k k) =
      if i = k then 14 else 0 := by
    intro i k
    simp only [dist4, min_self, isoDist]
    split_ifs with h
    · simp [rho4]; norm_num
    · simp only [rho4]; norm_num
  simp only [sumQuad, ball_isoDist, sum_singleton, h]
  simp; ring

/-- **Non-vacuity of the CLT.** The i.i.d. Rademacher array on `n + 1` nodes pairwise at
distance 2 (`θ ≡ 0`, `C = 0`, `M = 1`, `p = 5`, `m = 1`) satisfies every hypothesis of `clt_of_raw`,
which yields `sup_t |P(Sₙ/√(n+1) ≤ t) − Φ(t)| → 0`. -/
theorem rademacher_clt :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ t : ℝ,
      |(coins n).real {ω | (∑ i, rad n i ω) / sqrt ((n + 1 : ℕ) : ℝ) ≤ t} -
        cdf (gaussianReal 0 1) t| ≤ ε := by
  have hN : ∀ n : ℕ, (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := fun n ↦ Nat.cast_pos.mpr n.succ_pos
  have hNt : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  refine clt_of_raw (Ω := fun n ↦ Fin (n + 1) → Bool) (P := coins) (ι := fun n ↦ Fin (n + 1))
    (Y := rad) (d := isoDist) (θ := fun _ _ ↦ 0) (C := 0) (p := 5) (M := 1) (Θ := 0)
    (σ := fun n ↦ sqrt ((n + 1 : ℕ) : ℝ)) (m := fun _ ↦ 1)
    rad_moment (by norm_num)
    (fun n ↦ isPsiDependent_of_iIndepFun (rad_indep n) (rad_meas n)
      (fun i ↦ by simp [isoDist]) 0)
    le_rfl zero_le_one (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (fun n i ↦ rad_mean n i)
    (fun n ↦ sqrt_pos.mpr (hN n)) rad_var (fun _ ↦ one_pos)
    (T := fun n ↦ 4 / sqrt ((n + 1 : ℕ) : ℝ)) (Q := fun n ↦ 14 / ((n + 1 : ℕ) : ℝ))
    (fun n ↦ le_of_eq ?_) (fun n ↦ le_of_eq ?_) ?_ ?_ ?_ ?_
  · rw [sumTriple_iso]
    have hs := sqrt_pos.mpr (hN n)
    have h3 : sqrt ((n + 1 : ℕ) : ℝ) ^ 3 = ((n + 1 : ℕ) : ℝ) * sqrt ((n + 1 : ℕ) : ℝ) := by
      rw [pow_succ, sq_sqrt (hN n).le]
    rw [h3]; field_simp
  · rw [sumQuad_iso]
    have h4 : sqrt ((n + 1 : ℕ) : ℝ) ^ 4 = ((n + 1 : ℕ) : ℝ) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_sqrt (hN n).le]
    rw [h4]; field_simp
  · exact tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp hNt)
  · exact tendsto_const_nhds.div_atTop hNt
  · simp only [zero_rpow_pos (by norm_num : (0 : ℝ) < 1 - 1 / 5), mul_zero, zero_div]
    exact tendsto_const_nhds
  · simp only [zero_rpow_pos (by norm_num : (0 : ℝ) < 1 - 2 / 5), mul_zero, zero_div]
    exact tendsto_const_nhds

end Rademacher

end Witness
end KMS
end ExperimentLib
