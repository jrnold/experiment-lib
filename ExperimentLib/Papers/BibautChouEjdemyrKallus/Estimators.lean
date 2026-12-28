/-
The covariance estimators of Bibaut, Chou, Ejdemyr & Kallus (arXiv:2402.17637v2), Section 4, and
their exact expectations under the paper's design: `K` experiments, `n = 2m` units each, `m` per
arm, units independent given the assignment (§2.1). Everything is one entry `(g, h)` of the
`G × G` matrices (`X` is metric `g`, `Y` is metric `h`).

* `integral_tauHat_mul`: `E[τ̂_g(t) τ̂_h(s)] = τ_g(t)τ_h(s) + 1{s = t} (4/n) Ω̄_t`.
* `integral_sigmaHat` (§4.1): `E Σ̂_K = Λ_K + (1 − 1/K)(4/n) Ω̄_K`. The paper prints
  `Λ_K + (4/n) Ω̄_K`, dropping the factor `1 − 1/K`.
* `integral_tcHat` (§4.4): under homoskedasticity, `E Λ̂ᵀᶜ = Λ_K − (4/N) Ω`, not `Λ_K`;
  `integral_tcHat_fixed`: subtracting `(1 − 1/K)(4/n) Ω` is exactly unbiased.
* `integral_lam2Hat` (§4.2): `E Λ̂₂(t) = τ(t)τ(t)ᵀ − (μₜ₁ + μₜ₀)(μₜ₁ + μₜ₀)ᵀ/(n − 1)`, so the
  jackknifed second moment is biased under complete randomization (the paper calls it
  unbiased); `integral_jkHat` gives `E Λ̂ᴶᴷ` exactly (Proposition 2).
* `integral_cfHat`: the split-sample (cross-fold) covariance estimator is exactly unbiased.
-/
module

public import ExperimentLib.Papers.BibautChouEjdemyrKallus.Moments

@[expose] public section

open scoped BigOperators
open Finset MeasureTheory ProbabilityTheory

namespace ExperimentLib
namespace BibautChouEjdemyrKallus

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Units, conditional on the assignment: experiment, arm (`true` = treatment), index within
the arm. -/
abbrev Cell (K m : ℕ) := Fin K × Bool × Fin m

/-- The sign `2a − 1` of arm `a`. -/
def sgn (a : Bool) : ℝ := if a then 1 else -1

@[simp] lemma sgn_mul_self (a : Bool) : sgn a * sgn a = 1 := by cases a <;> simp [sgn]

/-- The weight of unit `u` in `τ̂(t) = n⁻¹ ∑_{Tᵢ = t} 2(2Aᵢ − 1)Dᵢ`, which is `(2Aᵤ − 1)/m`
inside experiment `t` (`n = 2m`) and `0` outside it. -/
noncomputable def wt {K : ℕ} (m : ℕ) (t : Fin K) (u : Cell K m) : ℝ :=
  if u.1 = t then sgn u.2.1 / m else 0

/-- [The estimated ATE](goal) `τ̂(t)` on a metric `Z`: treated mean minus control mean. -/
noncomputable def tauHat {K m : ℕ} (Z : Cell K m → Ω → ℝ) (t : Fin K) (ω : Ω) : ℝ :=
  ∑ u, wt m t u * Z u ω

lemma sum_wt {K m : ℕ} (t : Fin K) (f : Cell K m → ℝ) :
    ∑ u, wt m t u * f u = ((∑ j, f (t, true, j)) - ∑ j, f (t, false, j)) / m := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single t (fun k _ hk => by simp [wt, hk])
    (by simp)]
  simp only [wt, Fintype.sum_prod_type, Fintype.sum_bool, sgn, sub_div,
    Finset.sum_div, ite_true, Bool.false_eq_true, ite_false]
  congr 1 <;> simp [div_eq_inv_mul]

lemma sum_wt_wt {K m : ℕ} (t s : Fin K) (f : Cell K m → ℝ) :
    ∑ u, wt m t u * wt m s u * f u
      = if t = s then ((∑ j, f (t, true, j)) + ∑ j, f (t, false, j)) / (m * m) else 0 := by
  by_cases h : t = s
  · subst h
    simp only [↓reduceIte]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single t
      (fun k _ hk => by simp [wt, hk]) (by simp)]
    simp only [wt, Fintype.sum_prod_type, Fintype.sum_bool, add_div,
      Finset.sum_div]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;> simp [sgn] <;> ring
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hk : u.1 = t
    · have : u.1 ≠ s := hk ▸ h
      simp [wt, this]
    · simp [wt, hk]

/-- `∑_{i} ∑_{j ≠ i} f(i) g(j) = (∑ f)(∑ g) − ∑ f g`. -/
lemma sum_erase_mul {V : Type*} [Fintype V] [DecidableEq V] (f g : V → ℝ) :
    ∑ i, ∑ j ∈ univ.erase i, f i * g j = (∑ i, f i) * (∑ j, g j) - ∑ i, f i * g i := by
  simp_rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ _), mul_sub,
    Finset.sum_sub_distrib, Finset.sum_mul]

/-- A sum over the units of one experiment of a function of the arm only. -/
lemma sum_arm {m : ℕ} (f : Bool → ℝ) : ∑ i : Bool × Fin m, f i.1 = m * (f true + f false) := by
  simp [Fintype.sum_prod_type]; ring

/-- [The paper's model of a set of experiments](goal), for one entry `(g, h)`: unit-level data
(`UnitModel`) with cell means [`μX t a`, `μY t a`](hyp:hX,hY) and within-cell covariances
[`Ωc t a = Ω_{t,a}[g, h]`](hyp:hc) (§2.1, §4.1). -/
structure CellModel (P : Measure Ω) (K m : ℕ) extends UnitModel P (Cell K m) where
  /-- `E[D_g | T = t, A = a]`. -/
  μX : Fin K → Bool → ℝ
  /-- `E[D_h | T = t, A = a]`. -/
  μY : Fin K → Bool → ℝ
  /-- `Ω_{t,a}[g, h] = Cov(D_g, D_h | T = t, A = a)`. -/
  Ωc : Fin K → Bool → ℝ
  hX : ∀ u, toUnitModel.mX u = μX u.1 u.2.1
  hY : ∀ u, toUnitModel.mY u = μY u.1 u.2.1
  hc : ∀ u, toUnitModel.cXY u = Ωc u.1 u.2.1

namespace CellModel

variable {K m : ℕ} (M : CellModel P K m)

/-- The true ATE `τ_g(t)`. -/
def τX (t : Fin K) : ℝ := M.μX t true - M.μX t false
/-- The true ATE `τ_h(t)`. -/
def τY (t : Fin K) : ℝ := M.μY t true - M.μY t false
/-- `Cov(τ̂_g(t), τ̂_h(t)) = (Ω_{t,1} + Ω_{t,0})/m = (4/n) Ω̄_t` with `n = 2m`. -/
noncomputable def V (t : Fin K) : ℝ := (M.Ωc t true + M.Ωc t false) / m

/-- `Λ_K[g, h]`: the covariance of the true ATEs across the `K` experiments (§2.2). -/
noncomputable def LamK : ℝ :=
  (1 / K) * ∑ t, M.τX t * M.τY t - ((1 / K) * ∑ t, M.τX t) * ((1 / K) * ∑ t, M.τY t)

lemma sum_wt_mX (hm : (m : ℝ) ≠ 0) (t : Fin K) : ∑ u, wt m t u * M.mX u = M.τX t := by
  rw [sum_wt]; simp only [M.hX, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, τX]; field_simp

lemma sum_wt_mY (hm : (m : ℝ) ≠ 0) (t : Fin K) : ∑ u, wt m t u * M.mY u = M.τY t := by
  rw [sum_wt]; simp only [M.hY, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, τY]; field_simp

lemma sum_wt_wt_c (hm : (m : ℝ) ≠ 0) (t s : Fin K) :
    ∑ u, wt m t u * wt m s u * M.cXY u = if t = s then M.V t else 0 := by
  rw [sum_wt_wt]; split_ifs
  · simp only [M.hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, V]
    field_simp
  · rfl

omit [MeasurableSpace Ω] in
/-- `∑ₜ αₜ τ̂(t)` as one linear statistic. -/
lemma sum_tauHat (Z : Cell K m → Ω → ℝ) (α : Fin K → ℝ) (ω : Ω) :
    ∑ t, α t * tauHat Z t ω = ∑ u, (∑ t, α t * wt m t u) * Z u ω := by
  simp only [tauHat, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ => ?_; ring

/-- **Second moments of combinations of ATE estimates.**
[`E[(∑ αₜ τ̂_g(t))(∑ βₛ τ̂_h(s))] = (∑ αₜ τ_g(t))(∑ βₛ τ_h(s)) + ∑ αₜβₜ (4/n) Ω̄_t`](goal). -/
theorem integral_comb (hm : (m : ℝ) ≠ 0) (α β : Fin K → ℝ) :
    ∫ ω, (∑ t, α t * tauHat M.X t ω) * (∑ s, β s * tauHat M.Y s ω) ∂P
      = (∑ t, α t * M.τX t) * (∑ s, β s * M.τY s) + ∑ t, α t * β t * M.V t := by
  simp_rw [sum_tauHat]
  rw [M.integral_lin_mul_lin]
  congr 1
  · congr 1
    · simp only [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← M.sum_wt_mX hm t, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_; ring
    · simp only [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← M.sum_wt_mY hm t, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_; ring
  · have : ∀ u, (∑ t, α t * wt m t u) * (∑ s, β s * wt m s u) * M.cXY u
        = ∑ t, ∑ s, α t * β s * (wt m t u * wt m s u * M.cXY u) := by
      intro u; rw [Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_; ring
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, M.sum_wt_wt_c hm t]
    simp [mul_ite]

/-- [`E[τ̂_g(t) τ̂_h(s)] = τ_g(t)τ_h(s) + 1{t = s} (4/n) Ω̄_t`](goal): the noise term appears
only within one experiment. -/
theorem integral_tauHat_mul (hm : (m : ℝ) ≠ 0) (t s : Fin K) :
    ∫ ω, tauHat M.X t ω * tauHat M.Y s ω ∂P
      = M.τX t * M.τY s + if t = s then M.V t else 0 := by
  have := M.integral_comb hm (Pi.single t 1) (Pi.single s 1)
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at this
  rw [this]

/-- The estimated ATE is unbiased: [`E τ̂_g(t) = τ_g(t)`](goal). -/
theorem integral_tauHat [IsFiniteMeasure P] (hm : (m : ℝ) ≠ 0) (t : Fin K) :
    ∫ ω, tauHat M.X t ω ∂P = M.τX t := by
  unfold tauHat
  rw [integral_finsetSum _ fun u _ =>
    ((M.memX u).integrable one_le_two).const_mul _]
  simp_rw [integral_const_mul]; exact M.sum_wt_mX hm t

lemma integrable_tauHat_mul (t s : Fin K) :
    Integrable (fun ω => tauHat M.X t ω * tauHat M.Y s ω) P :=
  M.integrable_lin_mul_lin _ _ _ _

omit [MeasurableSpace Ω] in
lemma avg_tauHat (Z : Cell K m → Ω → ℝ) (ω : Ω) :
    (1 / K : ℝ) * ∑ t, tauHat Z t ω = ∑ u, (∑ t, (1 / K : ℝ) * wt m t u) * Z u ω := by
  rw [Finset.mul_sum, sum_tauHat]

lemma integrable_avg_mul :
    Integrable (fun ω => ((1 / K : ℝ) * ∑ t, tauHat M.X t ω)
      * ((1 / K : ℝ) * ∑ t, tauHat M.Y t ω)) P := by
  simp only [avg_tauHat]
  exact M.integrable_lin_mul_lin univ univ _ _

/-! ### §4.1: the naive estimator -/

/-- [The naive estimator](goal) `Σ̂_K[g, h]`, the empirical covariance of the estimated ATEs. -/
noncomputable def sigmaHat (ω : Ω) : ℝ :=
  (1 / K) * ∑ t, tauHat M.X t ω * tauHat M.Y t ω
    - ((1 / K) * ∑ t, tauHat M.X t ω) * ((1 / K) * ∑ t, tauHat M.Y t ω)

/-- **§4.1, corrected.** [`E Σ̂_K = Λ_K + (1 − 1/K)(4/n) Ω̄_K`](goal), where
`(4/n) Ω̄_K = K⁻¹ ∑ₜ (4/n) Ω̄_t`. The paper prints `Λ_K + (4/n) Ω̄_K`. -/
theorem integral_sigmaHat (hm : (m : ℝ) ≠ 0) :
    ∫ ω, M.sigmaHat ω ∂P = M.LamK + (1 - 1 / K) * ((1 / K) * ∑ t, M.V t) := by
  unfold sigmaHat
  rw [integral_sub ((integrable_finsetSum _ fun t _ => M.integrable_tauHat_mul t t).const_mul _)
    M.integrable_avg_mul, integral_const_mul,
    integral_finsetSum _ fun t _ => M.integrable_tauHat_mul t t]
  have h2 := M.integral_comb hm (fun _ => (1 / K : ℝ)) (fun _ => (1 / K : ℝ))
  simp only [← Finset.mul_sum] at h2
  rw [h2]
  simp only [M.integral_tauHat_mul hm, ite_true, Finset.sum_add_distrib, LamK]
  ring

/-! ### §4.4: the total-covariance estimator -/

/-- [The TC estimator](goal) `Λ̂ᵀᶜ_K[g, h] = Σ̂_K[g, h] − (4/n) Ω[g, h]`, `n = 2m`. -/
noncomputable def tcHat (Ωg : ℝ) (ω : Ω) : ℝ := M.sigmaHat ω - 4 / (2 * m) * Ωg

/-- **§4.4, corrected.** Under [homoskedasticity](hyp:hom) `Ω_{t,a} = Ω`,
[`E Λ̂ᵀᶜ_K = Λ_K − (4/N) Ω`](goal) with `N = Kn`; the paper says `E Λ̂ᵀᶜ_K = Λ_K`. -/
theorem integral_tcHat [IsProbabilityMeasure P] (hm : (m : ℝ) ≠ 0) (hK : (K : ℝ) ≠ 0)
    (Ωg : ℝ) (hom : ∀ t a, M.Ωc t a = Ωg) :
    ∫ ω, M.tcHat Ωg ω ∂P = M.LamK - 4 / (K * (2 * m)) * Ωg := by
  have hint : Integrable M.sigmaHat P := by
    unfold sigmaHat
    exact ((integrable_finsetSum _ fun t _ => M.integrable_tauHat_mul t t).const_mul _).sub
      M.integrable_avg_mul
  unfold tcHat
  rw [integral_sub hint (integrable_const _), integral_const, M.integral_sigmaHat hm]
  simp only [V, hom, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    probReal_univ, smul_eq_mul, one_mul]
  field_simp; ring

/-- **§4.4, repaired.** Under homoskedasticity, [`Σ̂_K − (1 − 1/K)(4/n) Ω` is exactly
unbiased for `Λ_K`](goal). -/
theorem integral_tcHat_fixed [IsProbabilityMeasure P] (hm : (m : ℝ) ≠ 0) (hK : (K : ℝ) ≠ 0)
    (Ωg : ℝ) (hom : ∀ t a, M.Ωc t a = Ωg) :
    ∫ ω, (M.sigmaHat ω - (1 - 1 / K) * (4 / (2 * m)) * Ωg) ∂P = M.LamK := by
  have hint : Integrable M.sigmaHat P := by
    unfold sigmaHat
    exact ((integrable_finsetSum _ fun t _ => M.integrable_tauHat_mul t t).const_mul _).sub
      M.integrable_avg_mul
  rw [integral_sub hint (integrable_const _), integral_const, M.integral_sigmaHat hm]
  simp only [V, hom, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    probReal_univ, smul_eq_mul, one_mul]
  field_simp; ring

/-! ### §4.2: the jackknifed covariance -/

/-- [The leave-one-out estimate](goal) `τ̂₋ᵢ(t) = (n − 1)⁻¹ ∑_{j ≠ i} D̃ⱼ` with
`D̃ = 2(2A − 1)D`, `n = 2m`, for unit `i` of experiment `t`. -/
noncomputable def tauLoo (Z : Cell K m → Ω → ℝ) (t : Fin K) (i : Bool × Fin m) (ω : Ω) : ℝ :=
  (1 / (2 * m - 1 : ℝ)) * ∑ j ∈ univ.erase i, 2 * sgn j.1 * Z (t, j) ω

/-- [The jackknifed second-moment matrix](goal) `Λ̂₂(t)[g, h] = n⁻¹ ∑ᵢ τ̂₋ᵢ,g(t) D̃ᵢ,h`. -/
noncomputable def lam2Hat (t : Fin K) (ω : Ω) : ℝ :=
  (1 / (2 * m : ℝ)) * ∑ i, tauLoo M.X t i ω * (2 * sgn i.1 * M.Y (t, i) ω)

/-- The units of experiment `t` as a `UnitModel`. -/
def expt (t : Fin K) : UnitModel P (Bool × Fin m) :=
  M.toUnitModel.comap (fun i => (t, i)) (fun i j h => by simpa using h)

lemma lam2Hat_eq (t : Fin K) (ω : Ω) :
    M.lam2Hat t ω = (1 / (2 * m : ℝ)) * (1 / (2 * m - 1 : ℝ)) *
      ∑ i, ∑ j ∈ univ.erase i, (2 * sgn i.1) * (2 * sgn j.1)
        * ((M.expt t).X j ω * (M.expt t).Y i ω) := by
  simp only [lam2Hat, tauLoo, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [expt, UnitModel.comap]; ring

lemma integrable_lam2Hat (t : Fin K) : Integrable (M.lam2Hat t) P := by
  have : M.lam2Hat t = fun ω => (1 / (2 * m : ℝ)) * (1 / (2 * m - 1 : ℝ)) *
      ∑ i, ∑ j ∈ univ.erase i, (2 * sgn i.1) * (2 * sgn j.1)
        * ((M.expt t).X j ω * (M.expt t).Y i ω) := funext (M.lam2Hat_eq t)
  rw [this]
  exact (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    ((M.expt t).integrable_mul j i).const_mul _).const_mul _

/-- **§4.2, corrected.** Under complete randomization (`m` units per arm),
[`E Λ̂₂(t) = τ(t)τ(t)ᵀ − (μₜ₁ + μₜ₀)(μₜ₁ + μₜ₀)ᵀ/(n − 1)`](goal), entry `(g, h)`. The paper
says the jackknifed second moment is unbiased for `τ(t)τ(t)ᵀ`; the extra term is the product of
the arm-mean sums, so it vanishes only for outcomes centred within the experiment. -/
theorem integral_lam2Hat (hm : (m : ℝ) ≠ 0) (hm1 : (2 * m - 1 : ℝ) ≠ 0) (t : Fin K) :
    ∫ ω, M.lam2Hat t ω ∂P = M.τX t * M.τY t
      - (M.μX t true + M.μX t false) * (M.μY t true + M.μY t false) / (2 * m - 1) := by
  simp_rw [M.lam2Hat_eq t]
  rw [integral_const_mul, (M.expt t).integral_offDiag']
  have hX : ∀ j, (M.expt t).mX j = M.μX t j.1 := fun j => M.hX (t, j)
  have hY : ∀ j, (M.expt t).mY j = M.μY t j.1 := fun j => M.hY (t, j)
  have e : ∀ i j : Bool × Fin m, (2 * sgn i.1) * (2 * sgn j.1)
      * ((M.expt t).mX j * (M.expt t).mY i)
      = (2 * sgn i.1 * M.μY t i.1) * (2 * sgn j.1 * M.μX t j.1) := by
    intro i j; rw [hX, hY]; ring
  simp_rw [e]
  rw [sum_erase_mul, sum_arm (fun a => 2 * sgn a * M.μY t a),
    sum_arm (fun a => 2 * sgn a * M.μX t a),
    sum_arm (fun a => 2 * sgn a * M.μY t a * (2 * sgn a * M.μX t a))]
  simp only [sgn, τX, τY, ite_true, Bool.false_eq_true, ite_false]
  field_simp; ring

/-- [The jackknifed covariance](goal)
`Λ̂ᴶᴷ_K[g, h] = K⁻¹ ∑ₜ Λ̂₂(t)[g, h] − (K⁻¹ ∑ₜ τ̂_g(t))(K⁻¹ ∑ₜ τ̂_h(t))`. -/
noncomputable def jkHat (ω : Ω) : ℝ :=
  (1 / K) * ∑ t, M.lam2Hat t ω
    - ((1 / K) * ∑ t, tauHat M.X t ω) * ((1 / K) * ∑ t, tauHat M.Y t ω)

/-- **Proposition 2, exact.** [`E Λ̂ᴶᴷ_K = Λ_K − K⁻² ∑ₜ (4/n) Ω̄_t
− K⁻¹ ∑ₜ (μₜ₁ + μₜ₀)(μₜ₁ + μₜ₀)ᵀ/(n − 1)`](goal). The second term is `−(4/N) Ω̄_K`, the
`O(M/N)` of Proposition 2; the third is `O(1/n)` and does not shrink with `K`. -/
theorem integral_jkHat (hm : (m : ℝ) ≠ 0) (hm1 : (2 * m - 1 : ℝ) ≠ 0) :
    ∫ ω, M.jkHat ω ∂P = M.LamK - (1 / K) * (1 / K) * ∑ t, M.V t
      - (1 / K) * ∑ t, (M.μX t true + M.μX t false) * (M.μY t true + M.μY t false)
          / (2 * m - 1) := by
  unfold jkHat
  rw [integral_sub ((integrable_finsetSum _ fun t _ => M.integrable_lam2Hat t).const_mul _)
    M.integrable_avg_mul, integral_const_mul,
    integral_finsetSum _ fun t _ => M.integrable_lam2Hat t]
  have h2 := M.integral_comb hm (fun _ => (1 / K : ℝ)) (fun _ => (1 / K : ℝ))
  simp only [← Finset.mul_sum] at h2
  rw [h2]
  simp only [M.integral_lam2Hat hm hm1, Finset.sum_sub_distrib, LamK]
  ring

/-- **Proposition 2, repaired.** If [the outcomes are centred within each
experiment](hyp:hcent) (`μₜ₁ + μₜ₀ = 0` for metric `g`) and [`|Ω_{t,a}[g, h]| ≤ B`](hyp:hB),
then [`|E Λ̂ᴶᴷ_K − Λ_K| ≤ 4B/N`](goal) with `N = Kn = 2Km`. -/
theorem abs_integral_jkHat_sub_le (hm : (m : ℝ) ≠ 0) (hm1 : (2 * m - 1 : ℝ) ≠ 0)
    (hK : (K : ℝ) ≠ 0) (hcent : ∀ t, M.μX t true + M.μX t false = 0) (B : ℝ)
    (hB : ∀ t a, |M.Ωc t a| ≤ B) :
    |∫ ω, M.jkHat ω ∂P - M.LamK| ≤ 4 * B / (K * (2 * m)) := by
  rw [M.integral_jkHat hm hm1]
  simp only [hcent, zero_mul, zero_div, Finset.sum_const_zero, mul_zero, sub_zero]
  have hKpos : (0 : ℝ) < K := lt_of_le_of_ne (Nat.cast_nonneg K) (Ne.symm hK)
  have hmpos : (0 : ℝ) < m := lt_of_le_of_ne (Nat.cast_nonneg m) (Ne.symm hm)
  have hV : ∀ t, |M.V t| ≤ 2 * B / m := by
    intro t; unfold V
    rw [abs_div, abs_of_pos hmpos, div_le_div_iff_of_pos_right hmpos]
    calc |M.Ωc t true + M.Ωc t false| ≤ |M.Ωc t true| + |M.Ωc t false| := abs_add_le _ _
      _ ≤ 2 * B := by linarith [hB t true, hB t false]
  have hsum : |∑ t, M.V t| ≤ K * (2 * B / m) := by
    calc |∑ t, M.V t| ≤ ∑ t, |M.V t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t : Fin K, 2 * B / m := Finset.sum_le_sum fun t _ => hV t
      _ = K * (2 * B / m) := by simp
  have : M.LamK - 1 / K * (1 / K) * ∑ t, M.V t - M.LamK = -((1 / K) * (1 / K) * ∑ t, M.V t) := by
    ring
  rw [this, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / K * (1 / K))]
  calc 1 / K * (1 / K) * |∑ t, M.V t| ≤ 1 / K * (1 / K) * (K * (2 * B / m)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 4 * B / (K * (2 * m)) := by field_simp; ring

end CellModel

/-! ### The jackknife counterexample: constant outcomes -/

/-- [Constant outcomes](goal) `X = Y = c` on a one-point probability space, a `CellModel` with
`μ = c`, `Ω = 0` and every true ATE `0`. -/
noncomputable def constModel (K m : ℕ) (c : ℝ) :
    CellModel (Measure.dirac ()) K m where
  X _ _ := c
  Y _ _ := c
  memX _ := memLp_const c
  memY _ := memLp_const c
  uncorr _ _ _ := by simp
  μX _ _ := c
  μY _ _ := c
  Ωc _ _ := 0
  hX _ := by simp [UnitModel.mX]
  hY _ := by simp [UnitModel.mY]
  hc _ := by simp [UnitModel.cXY, UnitModel.mX, UnitModel.mY]

/-- **§4.2 and Proposition 2, counterexample.** With constant outcomes `c`,
[`Λ_K = 0` but `E Λ̂ᴶᴷ_K = −4c²/(n − 1)`](goal), for every number of experiments `K ≥ 1` and
every arm size `m ≥ 1` (`n = 2m`): the jackknifed covariance is biased by a term of order `1/n`
that does not vanish as `K → ∞` when `c ≠ 0`. Constant outcomes violate the paper's standing
assumption that `Λ_SS` is positive definite; `altModel_jk` (`Jackknife.lean`) satisfies it. -/
theorem jk_counterexample (K m : ℕ) (hK : 0 < K) (hm : 0 < m) (c : ℝ) :
    (constModel K m c).LamK = 0 ∧
      ∫ ω, (constModel K m c).jkHat ω ∂(Measure.dirac ()) = -(4 * c ^ 2) / (2 * m - 1) := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hm1 : (2 * m - 1 : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hK' : (K : ℝ) ≠ 0 := by positivity
  have hL : (constModel K m c).LamK = 0 := by
    simp [CellModel.LamK, CellModel.τX, CellModel.τY, constModel]
  refine ⟨hL, ?_⟩
  rw [CellModel.integral_jkHat _ hm' hm1, hL]
  simp [CellModel.V, constModel]
  field_simp; ring

/-! ### Split-sample (cross-fold) covariance -/

section CrossFold

variable {U : Type*} [Fintype U] [DecidableEq U] {K : ℕ}

/-- [The split-sample covariance estimator](goal) for entry `(g, h)`:
`(1 − 1/K) K⁻¹ ∑ₜ τ̂⁽¹⁾_g(t) τ̂⁽²⁾_h(t) − K⁻² ∑_{s ≠ t} τ̂_g(s) τ̂_h(t)`, where `τ̂⁽¹⁾`, `τ̂⁽²⁾`
are ATE estimates from two disjoint folds of each experiment (weights `w1`, `w2`) and `τ̂` uses
the whole experiment (weights `w`). -/
noncomputable def cfHat (M : UnitModel P U) (w w1 w2 : Fin K → U → ℝ) (ω : Ω) : ℝ :=
  (1 - 1 / K) * ((1 / K) * ∑ t, (∑ u, w1 t u * M.X u ω) * (∑ u, w2 t u * M.Y u ω))
    - (1 / K) * (1 / K) * ∑ s, ∑ t ∈ univ.erase s,
        (∑ u, w s u * M.X u ω) * (∑ u, w t u * M.Y u ω)

/-- **The split-sample covariance is exactly unbiased.** If [each fold and each whole experiment
gives an unbiased ATE estimate](hyp:hw,hwY,h1,h2), [the folds are disjoint](hyp:hfold) and
[the experiments are disjoint](hyp:hexp), then [`E cfHat = Λ_K[g, h]`](goal) exactly, with no
noise term, no homoskedasticity and no centring. -/
theorem integral_cfHat (M : UnitModel P U) (w w1 w2 : Fin K → U → ℝ) (τX τY : Fin K → ℝ)
    (hw : ∀ t, ∑ u, w t u * M.mX u = τX t) (hwY : ∀ t, ∑ u, w t u * M.mY u = τY t)
    (h1 : ∀ t, ∑ u, w1 t u * M.mX u = τX t) (h2 : ∀ t, ∑ u, w2 t u * M.mY u = τY t)
    (hfold : ∀ t u, w1 t u * w2 t u = 0) (hexp : ∀ s t, s ≠ t → ∀ u, w s u * w t u = 0) :
    ∫ ω, cfHat M w w1 w2 ω ∂P
      = (1 / K) * ∑ t, τX t * τY t - ((1 / K) * ∑ t, τX t) * ((1 / K) * ∑ t, τY t) := by
  unfold cfHat
  rw [integral_sub, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_finsetSum, integral_finsetSum]
  · simp_rw [integral_finsetSum _ fun t _ => M.integrable_lin_mul_lin univ univ _ _]
    have e1 : ∀ t, ∫ ω, (∑ u, w1 t u * M.X u ω) * (∑ u, w2 t u * M.Y u ω) ∂P
        = τX t * τY t := fun t => by
      rw [M.integral_lin_mul_lin_disjoint _ _ (hfold t), h1, h2]
    have e2 : ∀ s, ∀ t ∈ univ.erase s,
        ∫ ω, (∑ u, w s u * M.X u ω) * (∑ u, w t u * M.Y u ω) ∂P = τX s * τY t := by
      intro s t ht
      rw [M.integral_lin_mul_lin_disjoint _ _ (hexp s t (Finset.ne_of_mem_erase ht).symm),
        hw, hwY]
    simp_rw [e1]
    rw [Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl (e2 s), sum_erase_mul]
    ring
  · exact fun s _ => integrable_finsetSum _ fun t _ => M.integrable_lin_mul_lin univ univ _ _
  · exact fun t _ => M.integrable_lin_mul_lin univ univ _ _
  · exact ((integrable_finsetSum _ fun t _ =>
      M.integrable_lin_mul_lin univ univ _ _).const_mul _).const_mul _
  · exact (integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ =>
      M.integrable_lin_mul_lin univ univ _ _).const_mul _

end CrossFold

/-! ### Split-sample folds in the paper's design -/

/-- Fold `k` of experiment `t` when each arm has `r + r` units: fold `0` takes the first `r`
units of each arm, fold `1` the last `r`; the weight is `(2Aᵤ − 1)/r`, so each fold's
`τ̂⁽ᵏ⁾(t)` is a difference in arm means over its own units. -/
noncomputable def wfold {K : ℕ} (r : ℕ) (k : Bool) (t : Fin K) (u : Cell K (r + r)) : ℝ :=
  if u.1 = t ∧ (decide ((u.2.2 : ℕ) < r) = k) then sgn u.2.1 / r else 0

lemma sum_fin_add_lt (r : ℕ) (k : Bool) (c : ℝ) :
    ∑ j : Fin (r + r), (if decide ((j : ℕ) < r) = k then c else 0) = r * c := by
  rw [Fin.sum_univ_add]
  cases k <;> simp

lemma sum_wfold {K : ℕ} (r : ℕ) (hr : (r : ℝ) ≠ 0) (k : Bool) (t : Fin K) (μ : Fin K → Bool → ℝ)
    (f : Cell K (r + r) → ℝ) (hf : ∀ u, f u = μ u.1 u.2.1) :
    ∑ u, wfold r k t u * f u = μ t true - μ t false := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single t (fun s _ hs => by simp [wfold, hs])
    (by simp)]
  simp only [wfold, true_and, Fintype.sum_prod_type, Fintype.sum_bool, hf, ite_mul, zero_mul]
  rw [sum_fin_add_lt r k, sum_fin_add_lt r k]
  simp [sgn]; field_simp; ring

/-- **The split-sample covariance in the paper's design is exactly unbiased.** With `r + r`
units per arm, [folds `0` and `1` of each experiment](hyp:wfold), `τ̂⁽¹⁾`, `τ̂⁽²⁾` from the two
folds and `τ̂` from the whole experiment, [`E cfHat = Λ_K[g, h]`](goal) for every `CellModel`:
heteroskedastic noise, uncentred outcomes and any `K ≥ 1`. -/
theorem integral_cfHat_cell {K r : ℕ} (M : CellModel P K (r + r)) (hr : (r : ℝ) ≠ 0) :
    ∫ ω, cfHat M.toUnitModel (fun t => wt (r + r) t) (wfold r true) (wfold r false) ω ∂P
      = M.LamK := by
  have hm : ((r + r : ℕ) : ℝ) ≠ 0 := by push_cast; intro h; apply hr; linarith
  rw [integral_cfHat M.toUnitModel _ _ _ M.τX M.τY (M.sum_wt_mX hm) (M.sum_wt_mY hm)
    (fun t => sum_wfold r hr true t M.μX _ M.hX)
    (fun t => sum_wfold r hr false t M.μY _ M.hY)]
  · rfl
  · intro t u; by_cases h : u.1 = t <;> simp [wfold, h]
    intro h1 h2; omega
  · intro s t hst u
    by_cases h : u.1 = s
    · have : u.1 ≠ t := h ▸ hst
      simp [wt, this]
    · simp [wt, h]

end BibautChouEjdemyrKallus
end ExperimentLib
