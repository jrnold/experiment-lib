/-
The jackknife of Bibaut, Chou, Ejdemyr & Kallus (arXiv:2402.17637v2), Section 4.2, under the fixed
arm sizes of the paper's design: a counterexample in which `Λ_SS` is positive definite, and what
centring at the experiment's sample mean leaves.

* `noiselessModel`: outcomes with no unit-level noise and any cell means.
* `altModel_jk`, `jk_theta1_inconsistent`: `Y = 1` for every unit (`β = 0`), `S = 1` in control, and
  `S = 2` or `S = 1` in treatment in alternate experiments. Then `θ₁(Λ_K) = 0` but
  `θ₁(Λ̂ᴶᴷ_K) = −20/(n − 27)` for every even `K`, which is `−20/73` at `n = 100`.
* `lam2_counterexample`: in one of those experiments `E Λ̂₂(t) = 10/11` but `τ(t)² = 1`.
* `jk_no_uniform_bound`: Proposition 2 fails: no constant `C` gives `|E Λ̂ᴶᴷ_K − Λ_K| ≤ CM/N`.
* `integral_lam2HatC`, `integral_jkHatC`: with outcomes centred at the experiment's pooled sample
  mean, `E Λ̂₂(t) = τ(t)τ(t)ᵀ + (4/n)Ω̄_t/(n − 1)`.
-/
module

public import ExperimentLib.Papers.BibautChouEjdemyrKallus.Estimators
public import ExperimentLib.Papers.BibautChouEjdemyrKallus.Identification

@[expose] public section

open scoped BigOperators
open Finset MeasureTheory ProbabilityTheory

namespace ExperimentLib
namespace BibautChouEjdemyrKallus

/-! ### A noiseless model with `Λ_SS` positive definite -/

/-- [Outcomes with no unit-level noise](goal): every unit of cell `(t, a)` has `X = μX t a` and
`Y = μY t a`, so every `Ω_{t,a}` is 0. -/
noncomputable def noiselessModel (K m : ℕ) (μX μY : Fin K → Bool → ℝ) :
    CellModel (Measure.dirac ()) K m where
  X u _ := μX u.1 u.2.1
  Y u _ := μY u.1 u.2.1
  memX _ := memLp_const _
  memY _ := memLp_const _
  uncorr _ _ _ := by simp
  μX := μX
  μY := μY
  Ωc _ _ := 0
  hX _ := by simp [UnitModel.mX]
  hY _ := by simp [UnitModel.mY]
  hc _ := by simp [UnitModel.cXY, UnitModel.mX, UnitModel.mY]

/-- The secondary metric of the counterexample: 1 in control; in treatment, 2 in every other
experiment and 1 in the rest. -/
def altS {K : ℕ} (t : Fin K) (a : Bool) : ℝ := if a = true ∧ (t : ℕ) % 2 = 1 then 2 else 1

/-- The primary metric of the counterexample: 1 for every unit. -/
def oneY {K : ℕ} (_ : Fin K) (_ : Bool) : ℝ := 1

lemma sum_alternate (L : ℕ) (f : ℕ → ℝ) :
    ∑ t : Fin (2 * L), f ((t : ℕ) % 2) = L * (f 0 + f 1) := by
  rw [Fin.sum_univ_eq_sum_range fun t => f (t % 2)]
  induction L with
  | zero => simp
  | succ L ih =>
    rw [show 2 * (L + 1) = 2 * L + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      show (2 * L) % 2 = 0 by omega, show (2 * L + 1) % 2 = 1 by omega]
    push_cast; ring

/-- [The exact values in the counterexample](goal) with `K = 2L` experiments of `n = 2m` units:
`Λ_SS = 1/4`, `Λ_SY = 0`, `Λ̂ᴶᴷ_SS = 1/4 − 13/(2(n − 1))`, and `Λ̂ᴶᴷ_SY = −5/(n − 1)`. -/
theorem altModel_jk (L m : ℕ) (hL : 0 < L) (hm : 0 < m) (ω : Unit) :
    (noiselessModel (2 * L) m altS altS).LamK = 1 / 4 ∧
      (noiselessModel (2 * L) m altS oneY).LamK = 0 ∧
      (noiselessModel (2 * L) m altS altS).jkHat ω = 1 / 4 - 13 / (2 * (2 * m - 1)) ∧
      (noiselessModel (2 * L) m altS oneY).jkHat ω = -5 / (2 * m - 1) := by
  have hL' : (L : ℝ) ≠ 0 := by positivity
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hm1 : (2 * m - 1 : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  -- sums over the alternating pattern
  have s1 : ∑ t : Fin (2 * L), (altS t true - altS t false) = L := by
    have := sum_alternate L fun r => (if r = 1 then (2 : ℝ) else 1) - 1
    simp only [altS, true_and, Bool.false_eq_true, false_and, ite_false]
    rw [this]; norm_num
  have s2 : ∑ t : Fin (2 * L), (altS t true - altS t false) * (altS t true - altS t false) = L := by
    have := sum_alternate L fun r =>
      ((if r = 1 then (2 : ℝ) else 1) - 1) * ((if r = 1 then (2 : ℝ) else 1) - 1)
    simp only [altS, true_and, Bool.false_eq_true, false_and, ite_false]
    rw [this]; norm_num
  have s3 : ∑ t : Fin (2 * L), (altS t true + altS t false) * (altS t true + altS t false)
      / (2 * m - 1) = L * (13 / (2 * m - 1)) := by
    have := sum_alternate L fun r =>
      ((if r = 1 then (2 : ℝ) else 1) + 1) * ((if r = 1 then (2 : ℝ) else 1) + 1) / (2 * m - 1)
    simp only [altS, true_and, Bool.false_eq_true, false_and, ite_false]
    rw [this]; norm_num; left; ring
  have s4 : ∑ t : Fin (2 * L), (altS t true + altS t false) * (1 + 1) / (2 * m - 1)
      = L * (10 / (2 * m - 1)) := by
    have := sum_alternate L fun r =>
      ((if r = 1 then (2 : ℝ) else 1) + 1) * (1 + 1) / (2 * m - 1)
    simp only [altS, true_and, Bool.false_eq_true, false_and, ite_false]
    rw [this]; norm_num; left; ring
  have hSS : (noiselessModel (2 * L) m altS altS).LamK = 1 / 4 := by
    simp only [CellModel.LamK, CellModel.τX, CellModel.τY, noiselessModel, s1, s2]
    push_cast; field_simp; norm_num
  have hSY : (noiselessModel (2 * L) m altS oneY).LamK = 0 := by
    simp [CellModel.LamK, CellModel.τX, CellModel.τY, noiselessModel, oneY]
  have hint : ∀ f : Unit → ℝ, ∫ x, f x ∂(Measure.dirac ()) = f ω := fun f => by
    rw [integral_dirac]
  refine ⟨hSS, hSY, ?_, ?_⟩
  · rw [← hint (noiselessModel (2 * L) m altS altS).jkHat, CellModel.integral_jkHat _ hm' hm1, hSS]
    simp only [CellModel.V, noiselessModel, s3]
    push_cast; field_simp; simp; ring
  · rw [← hint (noiselessModel (2 * L) m altS oneY).jkHat, CellModel.integral_jkHat _ hm' hm1, hSY]
    simp only [CellModel.V, noiselessModel, oneY, s4]
    push_cast; field_simp; simp; ring

/-- **§4.2, `Λ̂₂(t)` is biased.** In the same model with two experiments of `n = 100` units, for the
experiment with treatment mean 2 and control mean 1, [`τ(t)² = 1` but `E Λ̂₂(t) = 10/11`](goal). -/
theorem lam2_counterexample :
    let M := noiselessModel 2 50 altS altS
    M.τX 1 * M.τY 1 = 1 ∧ ∫ ω, M.lam2Hat 1 ω ∂(Measure.dirac ()) = 10 / 11 := by
  intro M
  have h : M.τX 1 * M.τY 1 = 1 := by
    simp [M, noiselessModel, CellModel.τX, CellModel.τY, altS]; norm_num
  refine ⟨h, ?_⟩
  rw [M.integral_lam2Hat (by norm_num) (by norm_num), h]
  simp [M, noiselessModel, altS]; norm_num

/-- **§4.2, the consistency corollary fails.** With `n = 100` units per experiment (50 per arm),
no unit-level noise, `Y = 1` for every unit, `S = 1` in control, and `S = 2` in treatment in every
other experiment and `S = 1` in the rest: [for every even number of experiments `K = 2L`,
`Λ_SS,K = 1/4` and `θ₁(Λ_K) = 0`, but `θ₁(Λ̂ᴶᴷ_K) = −20/73` with certainty](goal). So
`θ₁(Λ̂ᴶᴷ_K)` has a limit as `K → ∞` with `n` fixed, and the limit is wrong. -/
theorem jk_theta1_inconsistent (L : ℕ) (hL : 0 < L) (ω : Unit) :
    let SS := noiselessModel (2 * L) 50 altS altS
    let SY := noiselessModel (2 * L) 50 altS oneY
    SS.LamK = 1 / 4 ∧ theta1 (fun t (_ : Fin 1) => SY.τX t) SY.τY 0 = 0 ∧
      SY.jkHat ω / SS.jkHat ω = -20 / 73 := by
  intro SS SY
  obtain ⟨h1, h2, h3, h4⟩ := altModel_jk L 50 hL (by norm_num) ω
  refine ⟨h1, ?_, ?_⟩
  · rw [theta1_fin_one]
    have : lamSY (fun t (_ : Fin 1) => SY.τX t) SY.τY 0 = SY.LamK := rfl
    rw [this, h2, zero_div]
  · rw [h3, h4]; norm_num

/-- **Proposition 2 fails.** [There is no constant `C` with `|E Λ̂ᴶᴷ_K − Λ_K| ≤ C M/N` for every
`M > 0` and every design whose within-cell covariances are bounded by `M`](goal), even for a
diagonal entry (`X = Y`) with `Λ_K > 0`. The witness is `altModel_jk`, whose within-cell
covariances are 0, so it meets the bound for every `M > 0`. -/
theorem jk_no_uniform_bound :
    ¬ ∃ C : ℝ, ∀ (B : ℝ) (K m : ℕ) (M : CellModel (Measure.dirac ()) K m), 0 < B → 0 < K → 0 < m →
      M.X = M.Y → 0 < M.LamK → (∀ t a, |M.Ωc t a| ≤ B) →
      |∫ ω, M.jkHat ω ∂(Measure.dirac ()) - M.LamK| ≤ C * B / (K * (2 * m)) := by
  rintro ⟨C, hC⟩
  obtain ⟨h1, -, h3, -⟩ := altModel_jk 1 1 one_pos one_pos ()
  have hB : (0 : ℝ) < 1 / (|C| + 1) := by positivity
  have h := hC (1 / (|C| + 1)) (2 * 1) 1 (noiselessModel (2 * 1) 1 altS altS) hB (by norm_num)
    one_pos rfl (by rw [h1]; norm_num) (fun t a => by simpa [noiselessModel] using hB.le)
  rw [integral_dirac, h3, h1] at h
  have h5 : C * (1 / (|C| + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]; linarith [le_abs_self C]
  norm_num at h h5
  linarith

/-! ### Centring at the experiment's sample mean -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The pooled sample mean of `Z` over the `2m` units of experiment `t`. -/
noncomputable def poolMean {K m : ℕ} (Z : Cell K m → Ω → ℝ) (t : Fin K) (ω : Ω) : ℝ :=
  (1 / (2 * m : ℝ)) * ∑ i : Bool × Fin m, Z (t, i) ω

namespace CellModel

variable {K m : ℕ} (M : CellModel P K m)

/-- [The jackknifed second moment of outcomes centred at the experiment's sample mean](goal). -/
noncomputable def lam2HatC (t : Fin K) (ω : Ω) : ℝ :=
  (1 / (2 * m : ℝ)) * ∑ i : Bool × Fin m,
    ((1 / (2 * m - 1 : ℝ)) *
      ∑ j ∈ univ.erase i, 2 * sgn j.1 * (M.X (t, j) ω - poolMean M.X t ω))
    * (2 * sgn i.1 * (M.Y (t, i) ω - poolMean M.Y t ω))

omit [MeasurableSpace Ω] in
lemma sum_sgn_centred (c : ℝ) (z : Bool × Fin m → ℝ) :
    ∑ i, 2 * sgn i.1 * (z i - c) = ∑ i, 2 * sgn i.1 * z i := by
  have : ∑ i : Bool × Fin m, 2 * sgn i.1 * c = 0 := by
    rw [sum_arm fun a => 2 * sgn a * c]; simp [sgn]
  simp only [mul_sub, Finset.sum_sub_distrib, this, sub_zero]

/-- `Λ̂₂(t)` with centred outcomes as a difference of products of linear statistics. -/
lemma lam2HatC_eq (hm : (m : ℝ) ≠ 0) (t : Fin K) (ω : Ω) :
    M.lam2HatC t ω = (1 / (2 * m : ℝ)) * (1 / (2 * m - 1 : ℝ)) *
      ((∑ j, (2 * sgn j.1) * (M.expt t).X j ω) * (∑ i, (2 * sgn i.1) * (M.expt t).Y i ω)
        - 4 * (∑ i, (M.expt t).X i ω * (M.expt t).Y i ω
          - (1 / (2 * m : ℝ)) * ((∑ i, (1 : ℝ) * (M.expt t).X i ω)
            * ∑ i, (1 : ℝ) * (M.expt t).Y i ω))) := by
  set x : Bool × Fin m → ℝ := fun i => (M.expt t).X i ω with hx
  set y : Bool × Fin m → ℝ := fun i => (M.expt t).Y i ω with hy
  set cx := poolMean M.X t ω with hcx
  set cy := poolMean M.Y t ω with hcy
  have ex : cx = (1 / (2 * m : ℝ)) * ∑ i, x i := rfl
  have ey : cy = (1 / (2 * m : ℝ)) * ∑ i, y i := rfl
  have h1 : M.lam2HatC t ω = (1 / (2 * m : ℝ)) * (1 / (2 * m - 1 : ℝ)) *
      ∑ i, ∑ j ∈ univ.erase i, (2 * sgn i.1 * (y i - cy)) * (2 * sgn j.1 * (x j - cx)) := by
    simp only [lam2HatC, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hx, hy, hcx, hcy, expt, UnitModel.comap]; ring
  have h2 : ∑ i, (2 * sgn i.1 * (y i - cy)) * (2 * sgn i.1 * (x i - cx))
      = 4 * (∑ i, x i * y i - (1 / (2 * m : ℝ)) * ((∑ i, x i) * ∑ i, y i)) := by
    have e : ∀ i : Bool × Fin m, (2 * sgn i.1 * (y i - cy)) * (2 * sgn i.1 * (x i - cx))
        = 4 * (x i * y i) - 4 * cy * x i - 4 * cx * y i + 4 * cx * cy := by
      intro i
      calc _ = (sgn i.1 * sgn i.1) * (4 * ((y i - cy) * (x i - cx))) := by ring
        _ = _ := by rw [sgn_mul_self]; ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    rw [ex, ey]; push_cast; field_simp; ring
  rw [h1, sum_erase_mul, sum_sgn_centred, sum_sgn_centred, h2]
  simp only [one_mul]
  ring

lemma integrable_lam2HatC (hm : (m : ℝ) ≠ 0) (t : Fin K) : Integrable (M.lam2HatC t) P := by
  rw [show M.lam2HatC t = _ from funext (M.lam2HatC_eq hm t)]
  refine Integrable.const_mul (((M.expt t).integrable_lin_mul_lin univ univ _ _).sub
    (Integrable.const_mul (Integrable.sub (integrable_finsetSum _ fun i _ =>
      (M.expt t).integrable_mul i i) (Integrable.const_mul ?_ _)) _)) _
  exact (M.expt t).integrable_lin_mul_lin univ univ (fun _ => 1) fun _ => 1

/-- **§4.2, a feasible repair of the level bias.** With outcomes centred at the experiment's
pooled sample mean, [`E Λ̂₂(t) = τ(t)τ(t)ᵀ + (4/n) Ω̄_t/(n − 1)`](goal), where
`V t = (4/n) Ω̄_t` and `n = 2m`. The remaining bias does not depend on the outcome level. -/
theorem integral_lam2HatC (hm : (m : ℝ) ≠ 0) (hm1 : (2 * m - 1 : ℝ) ≠ 0) (t : Fin K) :
    ∫ ω, M.lam2HatC t ω ∂P = M.τX t * M.τY t + M.V t / (2 * m - 1) := by
  have hX : ∀ j, (M.expt t).mX j = M.μX t j.1 := fun j => M.hX (t, j)
  have hY : ∀ j, (M.expt t).mY j = M.μY t j.1 := fun j => M.hY (t, j)
  have hc : ∀ j, (M.expt t).cXY j = M.Ωc t j.1 := fun j => M.hc (t, j)
  have i1 := (M.expt t).integrable_lin_mul_lin univ univ (fun j => 2 * sgn j.1) fun i => 2 * sgn i.1
  have i2 := (M.expt t).integrable_lin_mul_lin univ univ (fun _ => 1) fun _ => 1
  have i3 : Integrable (fun ω => ∑ i, (M.expt t).X i ω * (M.expt t).Y i ω) P :=
    integrable_finsetSum _ fun i _ => (M.expt t).integrable_mul i i
  have i4 : Integrable (fun ω => 4 * (∑ i, (M.expt t).X i ω * (M.expt t).Y i ω
      - (1 / (2 * m : ℝ)) * ((∑ i, (1 : ℝ) * (M.expt t).X i ω)
        * ∑ i, (1 : ℝ) * (M.expt t).Y i ω))) P := (i3.sub (i2.const_mul _)).const_mul _
  simp_rw [M.lam2HatC_eq hm t]
  rw [integral_const_mul, integral_sub i1 i4,
    integral_const_mul, integral_sub i3 (i2.const_mul _), integral_const_mul,
    (M.expt t).integral_lin_mul_lin, (M.expt t).integral_lin_mul_lin,
    integral_finsetSum _ fun i _ => (M.expt t).integrable_mul i i]
  simp only [(M.expt t).integral_mul, ite_true, hX, hY, hc]
  rw [sum_arm fun a => 2 * sgn a * M.μX t a, sum_arm fun a => 2 * sgn a * M.μY t a,
    sum_arm fun a => 2 * sgn a * (2 * sgn a) * M.Ωc t a,
    sum_arm fun a => M.μX t a * M.μY t a + M.Ωc t a, sum_arm fun a => (1 : ℝ) * M.μX t a,
    sum_arm fun a => (1 : ℝ) * M.μY t a, sum_arm fun a => (1 : ℝ) * 1 * M.Ωc t a]
  simp only [sgn, τX, τY, V, ite_true, Bool.false_eq_true, ite_false]
  field_simp; ring

/-- [The jackknifed covariance of outcomes centred at each experiment's sample mean](goal). The
estimated ATEs are the same as without centring. -/
noncomputable def jkHatC (ω : Ω) : ℝ :=
  (1 / K) * ∑ t, M.lam2HatC t ω
    - ((1 / K) * ∑ t, tauHat M.X t ω) * ((1 / K) * ∑ t, tauHat M.Y t ω)

/-- **Proposition 2 with outcomes centred at the sample mean.**
[`E Λ̂ᴶᴷ_K = Λ_K − K⁻² ∑ₜ (4/n) Ω̄_t + K⁻¹ ∑ₜ (4/n) Ω̄_t/(n − 1)`](goal), that is
`Λ_K − (4/N) Ω̄_K + 4 Ω̄_K/(n(n − 1))`. The last term does not shrink with `K`. -/
theorem integral_jkHatC (hm : (m : ℝ) ≠ 0) (hm1 : (2 * m - 1 : ℝ) ≠ 0) :
    ∫ ω, M.jkHatC ω ∂P = M.LamK - (1 / K) * (1 / K) * ∑ t, M.V t
      + (1 / K) * ∑ t, M.V t / (2 * m - 1) := by
  unfold jkHatC
  rw [integral_sub ((integrable_finsetSum _ fun t _ => M.integrable_lam2HatC hm t).const_mul _)
    M.integrable_avg_mul, integral_const_mul,
    integral_finsetSum _ fun t _ => M.integrable_lam2HatC hm t]
  have h2 := M.integral_comb hm (fun _ => (1 / K : ℝ)) (fun _ => (1 / K : ℝ))
  simp only [← Finset.mul_sum] at h2
  rw [h2]
  simp only [M.integral_lam2HatC hm hm1, Finset.sum_add_distrib, LamK]
  ring

end CellModel

end BibautChouEjdemyrKallus
end ExperimentLib
