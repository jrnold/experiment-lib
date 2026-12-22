/-
Kojevnikov, Marmer & Song (2021), arXiv:1903.01059v6, Theorem 3.2: the central limit theorem for
ψ-dependent triangular arrays on growing networks.
-/
module

public import ExperimentLib.Papers.KojevnikovMarmerSong.Network
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The CLT for ψ-dependent arrays (KMS Theorem 3.2)

A triangular array: for each `n` a probability space `(Ω n, P n)`, a finite node set `ι n`, a
distance `d n`, centered variables `Y n i` with `E|Y n i|^p ≤ M` (`p > 4`), ψ-dependent with
constant `C` and coefficients `θ n s ≤ Θ`, and `σ n² = E(∑ᵢ Y n i)² > 0`.

* `clt_of_keyBound_le`: if the finite bound `keyBound` of `kolmogorov_le` is dominated by a
  sequence tending to zero, `sup_t |P(Sₙ/σₙ ≤ t) − Φ(t)| → 0`.
* `clt_of_raw`: the same from rate conditions on the raw triple and quadruple sums.
* `clt`: KMS Theorem 3.2 under KMS Assumption 3.4 (stated with `c_n(s, m; k)`), plus the extra
  condition `n² θ_{n,mₙ}^{1−2/p} / σₙ² → 0` that the paper's proof uses (Lemma A.2, the
  `R_{n,2}` term). For `4 < p < 6` the rates in Assumption 3.4 do not supply it; for `p ≥ 6` they
  do (checked by hand in the proof-check note, not in Lean).
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Filter Topology

namespace ExperimentLib
namespace KMS

/-- `θ'_s`: the coefficient `θ_s` for `s ≥ 1`, and `1` at `s = 0` (KMS set `θ_{n,0} = 1`). -/
def thetaPrime (θ : ℕ → ℝ) (s : ℕ) : ℝ := if s = 0 then 1 else θ s

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
  {Y : ∀ n, ι n → Ω n → ℝ} {d : ∀ n, ι n → ι n → ℕ} {θ : ℕ → ℕ → ℝ} {C p M Θ : ℝ}
  {σ : ℕ → ℝ} {m : ℕ → ℕ}

/-- Uniform Kolmogorov convergence from a vanishing majorant of `keyBound`. -/
theorem clt_of_keyBound_le (hY : ∀ n, MomentBound (P n) (Y n) p M) (hp : 4 < p)
    (hψ : ∀ n, IsPsiDependent (P n) (Y n) (d n) (θ n) C) (hC : 0 ≤ C) (hθ : ∀ n s, 0 ≤ θ n s)
    (hmean : ∀ n i, ∫ ω, Y n i ω ∂P n = 0) (hσ : ∀ n, 0 < σ n)
    (hσ2 : ∀ n, ∫ ω, (∑ i, Y n i ω) ^ 2 ∂P n = σ n ^ 2) (hm : ∀ n, 0 < m n) {G : ℕ → ℝ}
    (hBG : ∀ n, keyBound C M p (θ n) (d n) (m n) (σ n) ≤ G n) (hG : Tendsto G atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ t : ℝ,
      |(P n).real {ω | (∑ i, Y n i ω) / σ n ≤ t} - cdf (gaussianReal 0 1) t| ≤ ε := by
  intro ε hε
  have h2 : Tendsto (fun n ↦ 2 * sqrt (G n)) atTop (𝓝 0) := by
    simpa using (hG.sqrt).const_mul 2
  filter_upwards [h2.eventually (Iic_mem_nhds hε)] with n hn t
  exact (kolmogorov_le (hY n) hp (hψ n) hC (hθ n) (hmean n) (hσ n) (hσ2 n) (hm n) t).trans
    ((mul_le_mul_of_nonneg_left (sqrt_le_sqrt (hBG n)) zero_le_two).trans hn)

lemma min_rpow_le {θ a : ℝ} (hθ : 0 ≤ θ) (ha : 0 ≤ a) : (min θ 1) ^ a ≤ θ ^ a :=
  rpow_le_rpow (le_min hθ zero_le_one) (min_le_left _ _) ha

lemma min_rpow_anti {θ a b : ℝ} (hθ : 0 ≤ θ) (hb : 0 ≤ b) (hab : b ≤ a) :
    (min θ 1) ^ a ≤ (min θ 1) ^ b :=
  rpow_le_rpow_of_exponent_ge' (le_min hθ zero_le_one) (min_le_right _ _) hb hab

/-- The `ρ₁` and `ρ₂` terms of `keyBound` are dominated by the paper's rate quantities. -/
lemma far_terms_le {n : ℕ} {σ θm Θ : ℝ} (hσ : 0 < σ) (hθ : 0 ≤ θm) (hΘ : θm ≤ Θ) (hp : 4 < p)
    (hC : 0 ≤ C) (hM : 0 ≤ M) :
    sqrt (2 / π) * ((n : ℝ) ^ 2 * rho2 C M p θm / σ ^ 2) + n * (rho1 C M p n σ θm / σ) ≤
      sqrt (2 / π) * (4 * C * max 1 Θ + (3 * M + M * (1 + M))) *
          ((n : ℝ) ^ 2 * θm ^ (1 - 2 / p) / σ ^ 2) +
        2 * C * max 1 Θ * ((n : ℝ) ^ 2 * θm ^ (1 - 1 / p) / σ +
          (n : ℝ) ^ 2 * θm ^ (1 - 2 / p) / σ ^ 2) +
        2 * M * ((n : ℝ) ^ 2 * θm ^ (1 - 1 / p) / σ) := by
  have hp0 : 0 < p := by linarith
  have ha1 : 0 ≤ 1 - 1 / p := by rw [sub_nonneg, div_le_one hp0]; linarith
  have ha2 : 0 ≤ 1 - 2 / p := by rw [sub_nonneg, div_le_one hp0]; linarith
  have hab : 1 - 2 / p ≤ 1 - 1 / p := by gcongr; norm_num
  have hmax : max 1 θm ≤ max 1 Θ := max_le_max le_rfl hΘ
  have hm1 : 0 ≤ max 1 θm := le_trans zero_le_one (le_max_left _ _)
  have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast Nat.le_self_pow (by norm_num) n
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set u := (min θm 1) ^ (1 - 1 / p)
  set v := (min θm 1) ^ (1 - 2 / p)
  have hu0 : 0 ≤ u := rpow_nonneg (le_min hθ zero_le_one) _
  have hv0 : 0 ≤ v := rpow_nonneg (le_min hθ zero_le_one) _
  have huθ : u ≤ θm ^ (1 - 1 / p) := min_rpow_le hθ ha1
  have hvθ : v ≤ θm ^ (1 - 2 / p) := min_rpow_le hθ ha2
  have huv : u ≤ v := min_rpow_anti hθ ha2 hab
  have hπ : 0 ≤ sqrt (2 / π) := sqrt_nonneg _
  have hσ2 : 0 < σ ^ 2 := by positivity
  -- ρ₂ part.
  have hr2 : rho2 C M p θm ≤ (4 * C * max 1 Θ + (3 * M + M * (1 + M))) * θm ^ (1 - 2 / p) := by
    unfold rho2
    have h4 := mul_le_mul_of_nonneg_left hmax (by positivity : (0 : ℝ) ≤ 4 * C)
    refine mul_le_mul ?_ hvθ hv0 (by positivity)
    linarith
  have e2 : sqrt (2 / π) * ((n : ℝ) ^ 2 * rho2 C M p θm / σ ^ 2) ≤
      sqrt (2 / π) * (4 * C * max 1 Θ + (3 * M + M * (1 + M))) *
        ((n : ℝ) ^ 2 * θm ^ (1 - 2 / p) / σ ^ 2) := by
    calc sqrt (2 / π) * ((n : ℝ) ^ 2 * rho2 C M p θm / σ ^ 2)
        ≤ sqrt (2 / π) * ((n : ℝ) ^ 2 *
            ((4 * C * max 1 Θ + (3 * M + M * (1 + M))) * θm ^ (1 - 2 / p)) / σ ^ 2) := by
          gcongr
      _ = _ := by ring
  -- ρ₁ part.
  have e1 : (n : ℝ) * (rho1 C M p n σ θm / σ) ≤
      2 * C * max 1 Θ * ((n : ℝ) ^ 2 * θm ^ (1 - 1 / p) / σ +
          (n : ℝ) ^ 2 * θm ^ (1 - 2 / p) / σ ^ 2) +
        2 * M * ((n : ℝ) ^ 2 * θm ^ (1 - 1 / p) / σ) := by
    unfold rho1
    show (n : ℝ) * ((2 * C * n * (1 + 1 / σ) * max 1 θm + 2 * M) * u / σ) ≤ _
    have hsplit : (n : ℝ) * ((2 * C * n * (1 + 1 / σ) * max 1 θm + 2 * M) * u / σ) =
        2 * C * max 1 θm * ((n : ℝ) ^ 2 * u / σ + (n : ℝ) ^ 2 * u / σ ^ 2) +
          2 * M * ((n : ℝ) * u / σ) := by
      field_simp
    rw [hsplit]
    have hA : (n : ℝ) ^ 2 * u / σ ≤ (n : ℝ) ^ 2 * θm ^ (1 - 1 / p) / σ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left huθ (by positivity)) hσ.le
    have hB : (n : ℝ) ^ 2 * u / σ ^ 2 ≤ (n : ℝ) ^ 2 * θm ^ (1 - 2 / p) / σ ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (huv.trans hvθ) (by positivity))
        hσ2.le
    have hD : (n : ℝ) * u / σ ≤ (n : ℝ) ^ 2 * θm ^ (1 - 1 / p) / σ :=
      div_le_div_of_nonneg_right (mul_le_mul hn2 huθ hu0 (by positivity)) hσ.le
    have hAB0 : 0 ≤ (n : ℝ) ^ 2 * u / σ + (n : ℝ) ^ 2 * u / σ ^ 2 := by positivity
    have h2C : 0 ≤ 2 * C * max 1 θm := by positivity
    calc 2 * C * max 1 θm * ((n : ℝ) ^ 2 * u / σ + (n : ℝ) ^ 2 * u / σ ^ 2) +
          2 * M * ((n : ℝ) * u / σ)
        ≤ 2 * C * max 1 Θ * ((n : ℝ) ^ 2 * u / σ + (n : ℝ) ^ 2 * u / σ ^ 2) +
          2 * M * ((n : ℝ) ^ 2 * θm ^ (1 - 1 / p) / σ) := by
          refine add_le_add (mul_le_mul_of_nonneg_right ?_ hAB0)
            (mul_le_mul_of_nonneg_left hD (by positivity))
          exact mul_le_mul_of_nonneg_left hmax (by positivity)
      _ ≤ _ := by
          refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add hA hB) ?_) le_rfl
          exact mul_nonneg (by positivity) (le_trans zero_le_one (le_max_left _ _))
  linarith

/-- **CLT from raw rate conditions.** If `S₃/σ³ ≤ Tₙ → 0`, `S₄/σ⁴ ≤ Qₙ → 0`,
`n² θ_{m}^{1−1/p}/σ → 0` and `n² θ_{m}^{1−2/p}/σ² → 0`, the normalized sum is asymptotically
standard normal, uniformly in `t`. -/
theorem clt_of_raw (hY : ∀ n, MomentBound (P n) (Y n) p M) (hp : 4 < p)
    (hψ : ∀ n, IsPsiDependent (P n) (Y n) (d n) (θ n) C) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hθ : ∀ n s, 0 ≤ θ n s) (hΘ : ∀ n s, θ n s ≤ Θ)
    (hmean : ∀ n i, ∫ ω, Y n i ω ∂P n = 0) (hσ : ∀ n, 0 < σ n)
    (hσ2 : ∀ n, ∫ ω, (∑ i, Y n i ω) ^ 2 ∂P n = σ n ^ 2) (hm : ∀ n, 0 < m n)
    {T Q : ℕ → ℝ} (hT : ∀ n, sumTriple C M p (θ n) (d n) (m n) / σ n ^ 3 ≤ T n)
    (hQ : ∀ n, sumQuad C M p (θ n) (d n) (m n) / σ n ^ 4 ≤ Q n)
    (hT0 : Tendsto T atTop (𝓝 0)) (hQ0 : Tendsto Q atTop (𝓝 0))
    (h1 : Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ) ^ 2 * θ n (m n) ^ (1 - 1 / p) / σ n)
      atTop (𝓝 0))
    (h2 : Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ) ^ 2 * θ n (m n) ^ (1 - 2 / p) / σ n ^ 2)
      atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ t : ℝ,
      |(P n).real {ω | (∑ i, Y n i ω) / σ n ≤ t} - cdf (gaussianReal 0 1) t| ≤ ε := by
  refine clt_of_keyBound_le hY hp hψ hC hθ hmean hσ hσ2 hm
    (G := fun n ↦ sqrt (2 / π) * sqrt (Q n) + (sqrt (2 / π) *
      (4 * C * max 1 Θ + (3 * M + M * (1 + M))) *
      ((Fintype.card (ι n) : ℝ) ^ 2 * θ n (m n) ^ (1 - 2 / p) / σ n ^ 2) +
      2 * C * max 1 Θ * ((Fintype.card (ι n) : ℝ) ^ 2 * θ n (m n) ^ (1 - 1 / p) / σ n +
        (Fintype.card (ι n) : ℝ) ^ 2 * θ n (m n) ^ (1 - 2 / p) / σ n ^ 2) +
      2 * M * ((Fintype.card (ι n) : ℝ) ^ 2 * θ n (m n) ^ (1 - 1 / p) / σ n)) + T n)
    (fun n ↦ ?_) ?_
  · have hs : sqrt (sumQuad C M p (θ n) (d n) (m n)) / σ n ^ 2 ≤ sqrt (Q n) := by
      have hσ4 : sqrt (σ n ^ 4) = σ n ^ 2 := by
        rw [show σ n ^ 4 = (σ n ^ 2) ^ 2 by ring, sqrt_sq (by positivity)]
      rw [← hσ4, ← sqrt_div' _ (by positivity)]
      exact sqrt_le_sqrt (hQ n)
    have hf := far_terms_le (n := Fintype.card (ι n)) (hσ n) (hθ n (m n)) (hΘ n (m n)) hp hC hM
    have key : keyBound C M p (θ n) (d n) (m n) (σ n) =
        sqrt (2 / π) * (sqrt (sumQuad C M p (θ n) (d n) (m n)) / σ n ^ 2) +
        (sqrt (2 / π) * ((Fintype.card (ι n) : ℝ) ^ 2 * rho2 C M p (θ n (m n)) / σ n ^ 2) +
          Fintype.card (ι n) * (rho1 C M p (Fintype.card (ι n)) (σ n) (θ n (m n)) / σ n)) +
        sumTriple C M p (θ n) (d n) (m n) / σ n ^ 3 := by
      unfold keyBound; ring
    rw [key]
    have h1 := mul_le_mul_of_nonneg_left hs (sqrt_nonneg (2 / π))
    have h3 := hT n
    linarith
  · have : Tendsto (fun n ↦ sqrt (2 / π) * sqrt (Q n) + (sqrt (2 / π) *
        (4 * C * max 1 Θ + (3 * M + M * (1 + M))) *
        ((Fintype.card (ι n) : ℝ) ^ 2 * θ n (m n) ^ (1 - 2 / p) / σ n ^ 2) +
        2 * C * max 1 Θ * ((Fintype.card (ι n) : ℝ) ^ 2 * θ n (m n) ^ (1 - 1 / p) / σ n +
          (Fintype.card (ι n) : ℝ) ^ 2 * θ n (m n) ^ (1 - 2 / p) / σ n ^ 2) +
        2 * M * ((Fintype.card (ι n) : ℝ) ^ 2 * θ n (m n) ^ (1 - 1 / p) / σ n)) + T n) atTop
        (𝓝 (sqrt (2 / π) * sqrt 0 + (sqrt (2 / π) * (4 * C * max 1 Θ + (3 * M + M * (1 + M))) *
          0 + 2 * C * max 1 Θ * (0 + 0) + 2 * M * 0) + 0)) :=
      ((tendsto_const_nhds.mul hQ0.sqrt).add (((tendsto_const_nhds.mul h2).add
        (tendsto_const_nhds.mul (h1.add h2))).add (tendsto_const_nhds.mul h1))).add hT0
    simpa using this

/-- The constant `K₃` of `rho3_le_thetaPrime`. -/
def K3 (C M Θ : ℝ) : ℝ := 12 * C * max 1 Θ + (4 * M + 2 * M * (1 + M)) + (1 + 3 * M)

/-- The constant `K₄` of `rho4_le_thetaPrime`. -/
def K4 (C M Θ : ℝ) : ℝ :=
  36 * C * max 1 Θ + (6 * M + 2 * M * (1 + 2 * M)) + ((1 + 4 * M) + (1 + 2 * M) * (1 + 2 * M))

lemma K3_nonneg (hC : 0 ≤ C) (hM : 0 ≤ M) : 0 ≤ K3 C M Θ := by
  unfold K3
  have : 0 ≤ max 1 Θ := le_trans zero_le_one (le_max_left _ _)
  positivity

lemma K4_nonneg (hC : 0 ≤ C) (hM : 0 ≤ M) : 0 ≤ K4 C M Θ := by
  unfold K4
  have : 0 ≤ max 1 Θ := le_trans zero_le_one (le_max_left _ _)
  positivity

/-- `ρ₃(s) ≤ K₃ θ'_s^{1−3/p}`. -/
lemma rho3_le_thetaPrime {θ : ℕ → ℝ} (hθ : ∀ s, 0 ≤ θ s) (hΘ : ∀ s, θ s ≤ Θ) (hp : 4 < p)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (s : ℕ) :
    rho3 C M p θ s ≤ K3 C M Θ * thetaPrime θ s ^ (1 - 3 / p) := by
  have hp0 : 0 < p := by linarith
  have ha : 0 ≤ 1 - 3 / p := by rw [sub_nonneg, div_le_one hp0]; linarith
  have hK : 0 ≤ 12 * C * max 1 Θ := mul_nonneg (by positivity)
    (le_trans zero_le_one (le_max_left _ _))
  have hmax0 : 0 ≤ max 1 Θ := le_trans zero_le_one (le_max_left _ _)
  unfold rho3 thetaPrime K3
  split_ifs with h
  · rw [one_rpow, mul_one]
    have : 0 ≤ 12 * C * max 1 Θ := by positivity
    nlinarith
  · have := min_rpow_le (hθ s) ha
    have h0 : 0 ≤ (min (θ s) 1) ^ (1 - 3 / p) := rpow_nonneg (le_min (hθ s) zero_le_one) _
    have hmax : max 1 (θ s) ≤ max 1 Θ := max_le_max le_rfl (hΘ s)
    have hc := mul_le_mul_of_nonneg_left hmax (by positivity : (0 : ℝ) ≤ 12 * C)
    refine mul_le_mul ?_ this h0 (by positivity)
    nlinarith

/-- `ρ₄(s) ≤ K₄ θ'_s^{1−4/p}`. -/
lemma rho4_le_thetaPrime {θ : ℕ → ℝ} (hθ : ∀ s, 0 ≤ θ s) (hΘ : ∀ s, θ s ≤ Θ) (hp : 4 < p)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (s : ℕ) :
    rho4 C M p θ s ≤ K4 C M Θ * thetaPrime θ s ^ (1 - 4 / p) := by
  have hp0 : 0 < p := by linarith
  have ha : 0 ≤ 1 - 4 / p := by rw [sub_nonneg, div_le_one hp0]; linarith
  have hK : 0 ≤ 36 * C * max 1 Θ := mul_nonneg (by positivity)
    (le_trans zero_le_one (le_max_left _ _))
  have hmax0 : 0 ≤ max 1 Θ := le_trans zero_le_one (le_max_left _ _)
  unfold rho4 thetaPrime K4
  split_ifs with h
  · rw [one_rpow, mul_one]
    have : 0 ≤ 36 * C * max 1 Θ := by positivity
    nlinarith
  · have := min_rpow_le (hθ s) ha
    have h0 : 0 ≤ (min (θ s) 1) ^ (1 - 4 / p) := rpow_nonneg (le_min (hθ s) zero_le_one) _
    have hmax : max 1 (θ s) ≤ max 1 Θ := max_le_max le_rfl (hΘ s)
    have hc := mul_le_mul_of_nonneg_left hmax (by positivity : (0 : ℝ) ≤ 36 * C)
    refine mul_le_mul ?_ this h0 (by positivity)
    nlinarith

/-- **KMS Theorem 3.2 (CLT), with an added rate condition.** Let `Y` be a centered ψ-dependent
triangular array (Assumption 2.1, unconditional and scalar) with `sup E|Y|^p ≤ M` for some `p > 4`
(Assumption 3.3) and `σₙ² = Var(∑ Yₙᵢ) > 0`. Suppose there are `mₙ ≥ 1` with

* `(n/σₙ³) ∑_s c_n(s, mₙ; 1) θ'_{n,s}^{1−3/p} → 0` and
  `(n/σₙ⁴) ∑_s c_n(s, mₙ; 2) θ'_{n,s}^{1−4/p} → 0` (Assumption 3.4, `k = 1, 2`),
* `n² θ_{n,mₙ}^{1−1/p} / σₙ → 0` (Assumption 3.4), and
* `n² θ_{n,mₙ}^{1−2/p} / σₙ² → 0` (**added**; used by the paper's proof. The rates in 3.4 do not
  supply it for `4 < p < 6`; for `p ≥ 6` they do, by a hand derivation that is not in Lean).

Then `sup_t |P(Sₙ/σₙ ≤ t) − Φ(t)| → 0`. Distances must be symmetric and bounded by some `Dₙ`
(on a finite network the sums over `s` are finite). `d` is `ℕ`-valued, so nodes in different
components get a finite distance and are counted in the sums over `s`. -/
theorem clt (hY : ∀ n, MomentBound (P n) (Y n) p M) (hp : 4 < p)
    (hψ : ∀ n, IsPsiDependent (P n) (Y n) (d n) (θ n) C) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hθ : ∀ n s, 0 ≤ θ n s) (hΘ : ∀ n s, θ n s ≤ Θ)
    (hmean : ∀ n i, ∫ ω, Y n i ω ∂P n = 0) (hσ : ∀ n, 0 < σ n)
    (hσ2 : ∀ n, ∫ ω, (∑ i, Y n i ω) ^ 2 ∂P n = σ n ^ 2) (hm : ∀ n, 0 < m n)
    (hsymm : ∀ n i j, d n i j = d n j i) {D : ℕ → ℕ} (hD : ∀ n i j, d n i j ≤ D n)
    (hk1 : Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ) / σ n ^ 3 *
      ∑ s ∈ range (D n + 1), cn (d n) s (m n) 1 * thetaPrime (θ n) s ^ (1 - 3 / p))
      atTop (𝓝 0))
    (hk2 : Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ) / σ n ^ 4 *
      ∑ s ∈ range (D n + 1), cn (d n) s (m n) 2 * thetaPrime (θ n) s ^ (1 - 4 / p))
      atTop (𝓝 0))
    (h1 : Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ) ^ 2 * θ n (m n) ^ (1 - 1 / p) / σ n)
      atTop (𝓝 0))
    (h2 : Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ) ^ 2 * θ n (m n) ^ (1 - 2 / p) / σ n ^ 2)
      atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ t : ℝ,
      |(P n).real {ω | (∑ i, Y n i ω) / σ n ≤ t} - cdf (gaussianReal 0 1) t| ≤ ε := by
  have hK₃ : 0 ≤ K3 C M Θ := K3_nonneg hC hM
  have hK₄ : 0 ≤ K4 C M Θ := K4_nonneg hC hM
  have htp : ∀ n s (r : ℝ), 0 ≤ thetaPrime (θ n) s ^ r := fun n s r ↦ by
    unfold thetaPrime; split_ifs
    · norm_num
    · exact rpow_nonneg (hθ n s) _
  refine clt_of_raw hY hp hψ hC hM hθ hΘ hmean hσ hσ2 hm
    (T := fun n ↦ 2 * K3 C M Θ * ((Fintype.card (ι n) : ℝ) / σ n ^ 3 *
      ∑ s ∈ range (D n + 1), cn (d n) s (m n) 1 * thetaPrime (θ n) s ^ (1 - 3 / p)))
    (Q := fun n ↦ 4 * K4 C M Θ * ((Fintype.card (ι n) : ℝ) / σ n ^ 4 *
      ∑ s ∈ range (D n + 1), cn (d n) s (m n) 2 * thetaPrime (θ n) s ^ (1 - 4 / p)))
    (fun n ↦ ?_) (fun n ↦ ?_) (by simpa using hk1.const_mul (2 * K3 C M Θ))
    (by simpa using hk2.const_mul (4 * K4 C M Θ)) h1 h2
  · have hS : sumTriple C M p (θ n) (d n) (m n) ≤ 2 * K3 C M Θ * (Fintype.card (ι n) : ℝ) *
        ∑ s ∈ range (D n + 1), cn (d n) s (m n) 1 * thetaPrime (θ n) s ^ (1 - 3 / p) := by
      refine (sumTriple_le (d n) (hsymm n) (hD n) (m n) (p := p) hC hM (hθ n)).trans ?_
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun s _ ↦ ?_
      have h := mul_le_mul (rho3_le_thetaPrime (hθ n) (hΘ n) hp hC hM s)
        (shellCount_le_cn (d n) (m n) s 1) (shellCount_nonneg _ _ _ _)
        (mul_nonneg hK₃ (htp n s _))
      simp only [Nat.cast_one] at h
      calc 2 * (rho3 C M p (θ n) s * shellCount (d n) (m n) s 1)
          ≤ 2 * (K3 C M Θ * thetaPrime (θ n) s ^ (1 - 3 / p) *
              ((Fintype.card (ι n) : ℝ) * cn (d n) s (m n) 1)) := by linarith
        _ = _ := by ring
    show _ ≤ 2 * K3 C M Θ * ((Fintype.card (ι n) : ℝ) / σ n ^ 3 *
      ∑ s ∈ range (D n + 1), cn (d n) s (m n) 1 * thetaPrime (θ n) s ^ (1 - 3 / p))
    calc sumTriple C M p (θ n) (d n) (m n) / σ n ^ 3
        ≤ (2 * K3 C M Θ * (Fintype.card (ι n) : ℝ) *
          ∑ s ∈ range (D n + 1), cn (d n) s (m n) 1 * thetaPrime (θ n) s ^ (1 - 3 / p)) /
            σ n ^ 3 := div_le_div_of_nonneg_right hS (pow_pos (hσ n) 3).le
      _ = _ := by ring
  · have hS : sumQuad C M p (θ n) (d n) (m n) ≤ 4 * K4 C M Θ * (Fintype.card (ι n) : ℝ) *
        ∑ s ∈ range (D n + 1), cn (d n) s (m n) 2 * thetaPrime (θ n) s ^ (1 - 4 / p) := by
      refine (sumQuad_le (d n) (hsymm n) (hD n) (m n) (p := p) hC hM (hθ n)).trans ?_
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun s _ ↦ ?_
      have h := mul_le_mul (rho4_le_thetaPrime (hθ n) (hΘ n) hp hC hM s)
        (shellCount_le_cn (d n) (m n) s 2) (shellCount_nonneg _ _ _ _)
        (mul_nonneg hK₄ (htp n s _))
      simp only [Nat.cast_ofNat] at h
      calc 4 * (rho4 C M p (θ n) s * shellCount (d n) (m n) s 2)
          ≤ 4 * (K4 C M Θ * thetaPrime (θ n) s ^ (1 - 4 / p) *
              ((Fintype.card (ι n) : ℝ) * cn (d n) s (m n) 2)) := by linarith
        _ = _ := by ring
    show _ ≤ 4 * K4 C M Θ * ((Fintype.card (ι n) : ℝ) / σ n ^ 4 *
      ∑ s ∈ range (D n + 1), cn (d n) s (m n) 2 * thetaPrime (θ n) s ^ (1 - 4 / p))
    calc sumQuad C M p (θ n) (d n) (m n) / σ n ^ 4
        ≤ (4 * K4 C M Θ * (Fintype.card (ι n) : ℝ) *
          ∑ s ∈ range (D n + 1), cn (d n) s (m n) 2 * thetaPrime (θ n) s ^ (1 - 4 / p)) /
            σ n ^ 4 := div_le_div_of_nonneg_right hS (pow_pos (hσ n) 4).le
      _ = _ := by ring

end KMS
end ExperimentLib
