/-
M4: exact variance of the Horvitz–Thompson estimator under cluster randomization with
no interference, and its expectation under a cluster random-effects outcome model.
-/
module

public import ExperimentLib.Core.Estimator
public import Causalean.Experimentation.DesignBased.ProductVariance

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]

/-- [Potential outcomes without interference](goal): each unit's outcome depends only on
its own treatment, [`y1` if treated](hyp:y1) and [`y0` otherwise](hyp:y0). -/
def noInterference (y1 y0 : U → ℝ) : U → (U → Bool) → ℝ :=
  fun i d => if d i then y1 i else y0 i

/-- For [a clustering](hyp:clus) and [unit values](hyp:y), the [total of the values
over cluster `c`](goal). -/
def clusterTotal (clus : U → C) (y : U → ℝ) (c : C) : ℝ :=
  ∑ i ∈ univ.filter (fun i => clus i = c), y i

/-- For [a clustering](hyp:clus), the [number of units in cluster `c`](goal). -/
def clusterSize (clus : U → C) (c : C) : ℕ := (univ.filter (fun i => clus i = c)).card

section Proofs

variable (clus : U → C)

/-- The coin variance of a two-valued statistic: `p(1−p)(a − b)²`. -/
lemma coin_Var_two_point (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a b : ℝ) :
    (coinDesign p hp0 hp1).Var (fun w => if w then a else b) = p * (1 - p) * (a - b) ^ 2 := by
  rw [FiniteDesign.Var_eq, coinDesign_E, coinDesign_E]
  simp only [if_true, Bool.false_eq_true, if_false]
  ring

omit [DecidableEq U] in
/-- Without interference the Horvitz–Thompson estimate is a sum of per-cluster
coin functions. -/
lemma tauHat_noInterference_eq (p : ℝ) (y1 y0 : U → ℝ) (z : C → Bool) :
    tauHat p clus (noInterference y1 y0) z
      = ∑ c, (1 / (Fintype.card U : ℝ)) *
          (if z c then clusterTotal clus y1 c / p else -(clusterTotal clus y0 c / (1 - p))) := by
  unfold tauHat
  rw [← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_fiberwise univ clus]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold clusterTotal
  have hmem : ∀ i ∈ univ.filter (fun i => clus i = c), z (clus i) = z c := by
    intro i hi; rw [(Finset.mem_filter.mp hi).2]
  by_cases hz : z c
  · rw [if_pos hz, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : z (clus i) = true := (hmem i hi).trans hz
    simp [noInterference, lift, unitTreatInd, treatInd, this]
    ring
  · rw [if_neg hz, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : z (clus i) = false := by rw [hmem i hi]; simpa using hz
    simp [noInterference, lift, unitTreatInd, treatInd, this]
    ring

omit [DecidableEq U] in
/-- **Exact variance, no interference.** Under cluster randomization with [a common
treatment probability strictly between zero and one](hyp:hp0,hp1), the Horvitz–Thompson
estimator has variance `(1/n)² ∑_k p(1−p) (T_k(1)/p + T_k(0)/(1−p))²`, where `T_k(d)` is
cluster `k`'s total potential outcome. At `p = 1/2` this is the paper's
`(1/n²) ∑_k (T_k(1) + T_k(0))²`. -/
theorem var_tauHat_noInterference (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (y1 y0 : U → ℝ) :
    (design (C := C) p hp0.le hp1.le).Var (tauHat p clus (noInterference y1 y0))
      = (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ c, p * (1 - p) *
          (clusterTotal clus y1 c / p + clusterTotal clus y0 c / (1 - p)) ^ 2 := by
  rw [FiniteDesign.Var_congr _ (tauHat_noInterference_eq clus p y1 y0)]
  simp only [design, clusterDesign, bernoulliDesign]
  rw [FiniteDesign.Var_prod_linear_comb (fun _ => coinDesign p hp0.le hp1.le)
    (fun _ => 1 / (Fintype.card U : ℝ))
    (fun c w => if w then clusterTotal clus y1 c / p else -(clusterTotal clus y0 c / (1 - p)))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [coin_Var_two_point]
  ring

omit [DecidableEq U] in
/-- **The worst case is a constant outcome** (`p = 1/2`). An outcome equal to [a constant
`a`](hyp:a) for every unit, with no treatment effect at all, has variance
`4a² ∑_k n_k² / n²`. So the paper's worst-case constant `ψ̄ = 4 max ψ²` bounds the size
of the outcome *levels*, not their noise. -/
theorem var_tauHat_const (a : ℝ) :
    (design (C := C) (1 / 2) (by norm_num) (by norm_num)).Var
        (tauHat (1 / 2) clus (noInterference (fun _ => a) (fun _ => a)))
      = 4 * a ^ 2 * ∑ c, ((clusterSize clus c : ℝ)) ^ 2 / (Fintype.card U : ℝ) ^ 2 := by
  rw [var_tauHat_noInterference clus (1 / 2) (by norm_num) (by norm_num)]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [clusterTotal, Finset.sum_const, nsmul_eq_mul, clusterSize]
  ring

section RandomEffects

variable {Ω : Type*} [Fintype Ω]

/-- [Second-moment conditions](goal) for a cluster random-effects model on [a finite
noise space](hyp:N): [cluster effects](hyp:u) with variance [σu2](hyp:σu2) and [unit
effects](hyp:e) with variance [σe2](hyp:σe2), all mean zero and mutually uncorrelated.
Only these moments are used; no distributional assumption is made. -/
structure RandomEffects (N : FiniteDesign Ω) (u : C → Ω → ℝ) (e : U → Ω → ℝ)
    (σu2 σe2 : ℝ) : Prop where
  u_mean : ∀ c, N.E (u c) = 0
  e_mean : ∀ i, N.E (e i) = 0
  u_cov : ∀ c, N.E (fun ω => u c ω * u c ω) = σu2
  e_cov : ∀ i j, N.E (fun ω => e i ω * e j ω) = if i = j then σe2 else 0
  ue_cov : ∀ c i, N.E (fun ω => u c ω * e i ω) = 0

/-- The random-effects outcome: [a level](hyp:m) plus the unit's [cluster effect](hyp:u)
and [unit effect](hyp:e). -/
def reOutcome (m : ℝ) (u : C → Ω → ℝ) (e : U → Ω → ℝ) (ω : Ω) : U → ℝ :=
  fun i => m + u (clus i) ω + e i ω

omit [DecidableEq U] [Fintype C] [Fintype Ω] in
lemma clusterTotal_reOutcome (m : ℝ) (u : C → Ω → ℝ) (e : U → Ω → ℝ) (ω : Ω) (c : C) :
    clusterTotal clus (reOutcome clus m u e ω) c
      = (clusterSize clus c : ℝ) * (m + u c ω)
        + ∑ i ∈ univ.filter (fun i => clus i = c), e i ω := by
  unfold clusterTotal reOutcome clusterSize
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]]
  simp [Finset.sum_const, nsmul_eq_mul]
  ring

omit [Fintype C] in
/-- Second moment of one cluster's term under the random-effects model. -/
lemma E_cluster_term_sq (N : FiniteDesign Ω) (u : C → Ω → ℝ) (e : U → Ω → ℝ)
    (σu2 σe2 m1 m0 p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hre : RandomEffects N u e σu2 σe2) (c : C) :
    N.E (fun ω => (clusterTotal clus (reOutcome clus m1 u e ω) c / p
        + clusterTotal clus (reOutcome clus m0 u e ω) c / (1 - p)) ^ 2)
      = (clusterSize clus c : ℝ) ^ 2 * (m1 / p + m0 / (1 - p)) ^ 2
        + ((clusterSize clus c : ℝ) ^ 2 * σu2 + (clusterSize clus c : ℝ) * σe2)
          / (p * (1 - p)) ^ 2 := by
  have hp : p ≠ 0 := hp0.ne'
  have h1p : 1 - p ≠ 0 := by linarith
  set F := univ.filter (fun i => clus i = c) with hF
  set n : ℝ := (clusterSize clus c : ℝ) with hn
  set K : ℝ := n * (m1 / p + m0 / (1 - p)) with hK
  set S : Ω → ℝ := fun ω => ∑ i ∈ F, e i ω with hS
  have hpt : ∀ ω, (clusterTotal clus (reOutcome clus m1 u e ω) c / p
        + clusterTotal clus (reOutcome clus m0 u e ω) c / (1 - p)) ^ 2
      = K ^ 2 + (2 * K / (p * (1 - p))) * (n * u c ω + S ω)
        + (1 / (p * (1 - p)) ^ 2) *
          (n ^ 2 * (u c ω * u c ω) + 2 * n * (u c ω * S ω) + S ω * S ω) := by
    intro ω
    rw [clusterTotal_reOutcome, clusterTotal_reOutcome]
    simp only [hK, hS, hn]
    field_simp
    ring
  have hES : N.E S = 0 := by
    simp only [hS]
    rw [FiniteDesign.E_sum]
    simp [hre.e_mean]
  have hEuS : N.E (fun ω => u c ω * S ω) = 0 := by
    simp only [hS, Finset.mul_sum]
    rw [FiniteDesign.E_sum]
    simp [hre.ue_cov]
  have hESS : N.E (fun ω => S ω * S ω) = n * σe2 := by
    simp only [hS, Finset.sum_mul_sum]
    rw [FiniteDesign.E_sum]
    rw [Finset.sum_congr rfl fun i _ => FiniteDesign.E_sum N F _]
    simp only [hre.e_cov, Finset.sum_ite_eq]
    rw [Finset.sum_congr rfl fun i hi => if_pos hi]
    simp [hn, clusterSize, hF, Finset.sum_const, nsmul_eq_mul]
  rw [N.E_congr hpt]
  simp only [FiniteDesign.E_add, FiniteDesign.E_const_mul, FiniteDesign.E_const,
    hre.u_mean, hES, hEuS, hESS, hre.u_cov c]
  simp only [hK]
  field_simp
  ring

/-- **Expected variance under cluster random effects.** Suppose outcomes are
`Y_i(d) = m_d + u_{c(i)} + e_i`, with [the random-effects moment conditions](hyp:hre).
Averaging the exact design variance over the outcome noise gives
`(1/n)² ∑_k [ p(1−p) n_k² (m₁/p + m₀/(1−p))² + (n_k² σu² + n_k σe²)/(p(1−p)) ]`.
The second term is the design-effect formula used by `clustersel`; the first is the price
the Horvitz–Thompson estimator pays for outcome *levels*. -/
theorem E_var_tauHat_randomEffects (N : FiniteDesign Ω) (u : C → Ω → ℝ) (e : U → Ω → ℝ)
    (σu2 σe2 m1 m0 p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hre : RandomEffects N u e σu2 σe2) :
    N.E (fun ω => (design (C := C) p hp0.le hp1.le).Var
        (tauHat p clus (noInterference (reOutcome clus m1 u e ω) (reOutcome clus m0 u e ω))))
      = (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ c,
          (p * (1 - p) * (clusterSize clus c : ℝ) ^ 2 * (m1 / p + m0 / (1 - p)) ^ 2
            + ((clusterSize clus c : ℝ) ^ 2 * σu2 + (clusterSize clus c : ℝ) * σe2)
              / (p * (1 - p))) := by
  have hp : p ≠ 0 := hp0.ne'
  have h1p : 1 - p ≠ 0 := by linarith
  rw [N.E_congr fun ω => var_tauHat_noInterference clus p hp0 hp1 _ _]
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [FiniteDesign.E_const_mul, E_cluster_term_sq clus N u e σu2 σe2 m1 m0 p hp0 hp1 hre c]
  field_simp

/-- **Centered outcomes recover `clustersel`'s formula.** When the levels satisfy
`m₁(1−p) + m₀p = 0` (e.g. `m₁ = m₀ = 0`, or regression-adjusted outcomes at `p = 1/2`),
the expected variance is `σ²/(n p(1−p)) · [1 + ρ(m_w − 1)]` with `σ² = σu² + σe²`,
`ρ = σu²/σ²` and `m_w = ∑ n_k²/n`: exactly `clustersel.criteria.variance`. -/
theorem E_var_tauHat_centered (N : FiniteDesign Ω) (u : C → Ω → ℝ) (e : U → Ω → ℝ)
    (σu2 σe2 m1 m0 p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hre : RandomEffects N u e σu2 σe2) (hσ : 0 < σu2 + σe2)
    (hU : 0 < Fintype.card U) (hlevel : m1 * (1 - p) + m0 * p = 0) :
    N.E (fun ω => (design (C := C) p hp0.le hp1.le).Var
        (tauHat p clus (noInterference (reOutcome clus m1 u e ω) (reOutcome clus m0 u e ω))))
      = (σu2 + σe2) / ((Fintype.card U : ℝ) * (p * (1 - p))) *
          (1 + σu2 / (σu2 + σe2) *
            ((∑ c, (clusterSize clus c : ℝ) ^ 2) / (Fintype.card U : ℝ) - 1)) := by
  have hp : p ≠ 0 := hp0.ne'
  have h1p : 1 - p ≠ 0 := by linarith
  have hn : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast hU.ne'
  have hσ' : σu2 + σe2 ≠ 0 := hσ.ne'
  have hlev : m1 / p + m0 / (1 - p) = 0 := by
    field_simp; linarith
  have hsizes : ∑ c, (clusterSize clus c : ℝ) = Fintype.card U := by
    have := Finset.card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := clus)
      (fun _ _ => Finset.mem_univ _)
    simp only [clusterSize]
    exact_mod_cast this.symm
  rw [E_var_tauHat_randomEffects clus N u e σu2 σe2 m1 m0 p hp0 hp1 hre]
  simp only [hlev, zero_pow two_ne_zero, mul_zero, zero_add]
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hsizes]
  field_simp
  ring

end RandomEffects

end Proofs

end ExperimentLib
