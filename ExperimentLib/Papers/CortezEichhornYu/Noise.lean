/-
Cortez, Eichhorn & Yu (arXiv:2205.14552v4), §2 and Appendix A: observation noise.

The paper observes `Y^obs_{i,t} = Y_i(z^t) + ε_{i,t}` with `ε_{i,t}` iid `N(0, σ²)`, independent
of the design. Only the first two moments and independence enter, so the noise here is any family
of real random variables on a probability space, one per unit and stage, that are square
integrable and pairwise independent, with mean zero and variance `σ²` (`Noise`). The Gaussian
noise of Assumption 3 is `Noise.gaussian`. The joint law of assignment and noise is the product of
the design's measure and the noise's measure (`joint`).

* `integral_joint`, `variance_joint`: the mean and variance of `F(ω) + Σ_k c_k ε_k` under the joint
  law. In `integral_joint` the coefficients may depend on the assignment.
* `estObs`: the estimator on noisy observations, `Σ_t w_t (1/n) Σ_i (Y_i(z^t) + ε_{i,t})`.
* `E_estObs`: the noise does not move the mean, so unbiasedness carries over
  (`unbiased_bernoulli_obs`).
* `var_estObs` (**exact**): `Var[estObs] = Var[est] + (σ²/n) Σ_t w_t²`. This is the law of total
  variance step in the proof of Lemma `eq:gen_var_bound`, with the paper's `O(σ² β α²/n)`
  computed exactly.
* `var_bernoulli_obs_le` (**Theorem `thm:ga_bern_var`**, with noise):
  `Var ≤ 4 (T + 1)² d_in d_out Y_max² /(n Δ^{2T}) + 4 (T + 1) σ² /(n Δ^{2T})`.
-/
module

public import ExperimentLib.Papers.CortezEichhornYu.Variance
public import Causalean.Stat.FiniteDesign.MeasureBridge
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open scoped BigOperators
open Finset MeasureTheory ProbabilityTheory
open Causalean.Experimentation.DesignBased

set_option linter.unusedSectionVars false

namespace CortezEichhornYu

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- [Observation noise](goal) indexed by `K` on a probability space `E`: [real random
variables](hyp:ε) that are [square integrable](hyp:memLp), [pairwise independent](hyp:indep), and
have [mean zero](hyp:mean) and [variance `σ²`](hyp:var). They need not be Gaussian or
identically distributed. -/
structure Noise (K E : Type*) [MeasurableSpace E] where
  /-- The law on the noise space. -/
  μ : Measure E
  prob : IsProbabilityMeasure μ
  /-- The noise variables. -/
  ε : K → E → ℝ
  /-- The noise variance `σ²`. -/
  σ2 : ℝ
  memLp : ∀ k, MemLp (ε k) 2 μ
  mean : ∀ k, ∫ e, ε k e ∂μ = 0
  var : ∀ k, Var[ε k; μ] = σ2
  indep : Pairwise fun k l => IndepFun (ε k) (ε l) μ

attribute [instance] Noise.prob

namespace Noise

/-- [Gaussian noise](goal), the paper's Assumption 3: independent `N(0, v)` variables, one per
index, as the coordinates of a product of Gaussian measures. -/
noncomputable def gaussian (K : Type*) [Fintype K] (v : NNReal) : Noise K (K → ℝ) where
  μ := Measure.pi fun _ => gaussianReal 0 v
  prob := inferInstance
  ε k e := e k
  σ2 := v
  memLp k := (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving
    (measurePreserving_eval (fun _ : K => gaussianReal 0 v) k)
  mean k := by
    have h := (measurePreserving_eval (fun _ : K => gaussianReal 0 v) k)
    have h2 := integral_map (μ := Measure.pi fun _ : K => gaussianReal 0 v)
      (φ := Function.eval k) h.measurable.aemeasurable (f := fun x : ℝ => x)
      measurable_id.aestronglyMeasurable
    rw [h.map_eq, integral_id_gaussianReal] at h2
    exact h2.symm
  var k := by
    have h := (measurePreserving_eval (fun _ : K => gaussianReal 0 v) k)
    have h2 := h.variance_fun_comp (f := fun x : ℝ => x) measurable_id.aemeasurable
    exact h2.trans variance_id_gaussianReal
  indep k l hkl :=
    (iIndepFun_pi (μ := fun _ : K => gaussianReal 0 v) (X := fun _ (x : ℝ) => x)
      fun _ => measurable_id.aemeasurable).indepFun hkl

variable {K E : Type*} [MeasurableSpace E] (ν : Noise K E)

lemma σ2_nonneg [Nonempty K] : 0 ≤ ν.σ2 := by
  obtain ⟨k⟩ := ‹Nonempty K›
  rw [← ν.var k]
  exact variance_nonneg _ _

variable [Fintype K]

lemma memLp_lin (c : K → ℝ) : MemLp (fun e => ∑ k, c k * ν.ε k e) 2 ν.μ :=
  memLp_finsetSum _ fun k _ => (ν.memLp k).const_mul (c k)

/-- [`Var(Σ_k c_k ε_k) = σ² Σ_k c_k²`](goal). -/
lemma variance_lin (c : K → ℝ) :
    Var[fun e => ∑ k, c k * ν.ε k e; ν.μ] = ∑ k, c k ^ 2 * ν.σ2 := by
  have h := IndepFun.variance_sum (μ := ν.μ) (X := fun k e => c k * ν.ε k e) (s := univ)
    (fun k _ => (ν.memLp k).const_mul (c k))
    (fun k _ l _ hkl => (ν.indep hkl).comp (measurable_const_mul (c k))
      (measurable_const_mul (c l)))
  have e : (∑ k, fun e => c k * ν.ε k e) = fun e => ∑ k, c k * ν.ε k e := by
    ext e; simp
  rw [e] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [variance_const_mul, ν.var k]

end Noise

section Joint

variable {Ω K E : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype K] [MeasurableSpace E] (D : FiniteDesign Ω) (ν : Noise K E)

/-- The [joint law of assignment and noise](goal): [the design](hyp:D) and [the noise](hyp:ν) are
independent. -/
noncomputable def joint : Measure (Ω × E) := D.toMeasure.prod ν.μ

instance : IsProbabilityMeasure (joint D ν) := by unfold joint; infer_instance

/-- **Mean under the joint law.** For [a statistic of the assignment](hyp:F) and [noise
coefficients that may depend on the assignment](hyp:c), [the mean of `F(ω) + Σ_k c_k(ω) ε_k` is
`E[F]`](goal). -/
theorem integral_joint (F : Ω → ℝ) (c : Ω → K → ℝ) :
    ∫ p, (F p.1 + ∑ k, c p.1 k * ν.ε k p.2) ∂(joint D ν) = D.E F := by
  unfold joint
  have hF : Integrable F D.toMeasure := (D.memLp_toMeasure F 1).integrable le_rfl
  have hc : ∀ k, Integrable (fun p : Ω × E => c p.1 k * ν.ε k p.2) (D.toMeasure.prod ν.μ) :=
    fun k => ((D.memLp_toMeasure (fun ω => c ω k) 1).integrable le_rfl).mul_prod
      ((ν.memLp k).integrable (by norm_num))
  rw [integral_add (hF.comp_fst ν.μ) (integrable_finsetSum _ fun k _ => hc k),
    integral_finsetSum _ fun k _ => hc k]
  have h0 : ∀ k, ∫ p : Ω × E, c p.1 k * ν.ε k p.2 ∂(D.toMeasure.prod ν.μ) = 0 := by
    intro k
    rw [integral_prod_mul (fun ω => c ω k) (ν.ε k), ν.mean k, mul_zero]
  rw [Finset.sum_eq_zero fun k _ => h0 k, add_zero, integral_fun_fst]
  simp [D.integral_toMeasure]

lemma memLp_joint (F : Ω → ℝ) (c : K → ℝ) :
    MemLp (fun p : Ω × E => F p.1 + ∑ k, c k * ν.ε k p.2) 2 (joint D ν) :=
  ((D.memLp_toMeasure F 2).comp_fst ν.μ).add ((ν.memLp_lin c).comp_snd D.toMeasure)

/-- **Variance under the joint law.** For [a statistic of the assignment](hyp:F) and [fixed noise
coefficients](hyp:c), [`Var(F(ω) + Σ_k c_k ε_k) = Var(F) + σ² Σ_k c_k²`](goal). -/
theorem variance_joint (F : Ω → ℝ) (c : K → ℝ) :
    Var[fun p => F p.1 + ∑ k, c k * ν.ε k p.2; joint D ν] = D.Var F + ∑ k, c k ^ 2 * ν.σ2 := by
  unfold joint
  rw [variance_add_prod (D.memLp_toMeasure F 2) (ν.memLp_lin c), D.variance_toMeasure,
    ν.variance_lin]

end Joint

/-- The [estimate from noisy observations](goal) `Σ_t w_t (1/n) Σ_i (Y_i(z^t) + ε_{i,t})` for
[the model](hyp:M), [nodes](hyp:x,T), [stage assignments](hyp:z) and [the noise values](hyp:ε). -/
noncomputable def estObs (M : Model U) (x : ℕ → ℝ) (T : ℕ) (z : ℕ → U → Bool)
    (ε : U × Fin (T + 1) → ℝ) : ℝ :=
  ∑ t : Fin (T + 1), wt x T t * ((1 / (Fintype.card U : ℝ)) * ∑ i, (M.Y i (z t) + ε (i, t)))

omit [DecidableEq U] in
/-- [The noisy estimate is the noiseless one plus a linear combination of the noise](goal). -/
theorem estObs_eq (M : Model U) (x : ℕ → ℝ) (T : ℕ) (z : ℕ → U → Bool)
    (ε : U × Fin (T + 1) → ℝ) :
    estObs M x T z ε = est M x T z
      + ∑ k : U × Fin (T + 1), wt x T k.2 / (Fintype.card U : ℝ) * ε k := by
  unfold estObs est
  rw [← Fin.sum_univ_eq_sum_range (fun t => wt x T t * ((1 / (Fintype.card U : ℝ)) *
    ∑ i, M.Y i (z t)))]
  conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_add_distrib, mul_add, mul_add]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

section Estimator

variable {Ω E : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace E] (D : FiniteDesign Ω) (Z : ℕ → Ω → U → Bool)

omit [DecidableEq U] in
/-- **The noise does not move the mean.** Under [any design](hyp:D) with [mean-zero
noise](hyp:ν), [`E[estObs] = E[est]`](goal). -/
theorem E_estObs (M : Model U) (x : ℕ → ℝ) (T : ℕ) (ν : Noise (U × Fin (T + 1)) E) :
    ∫ p, estObs M x T (fun t => Z t p.1) (fun k => ν.ε k p.2) ∂(joint D ν)
      = D.E (fun ω => est M x T (fun t => Z t ω)) := by
  simp only [estObs_eq]
  exact integral_joint D ν (fun ω => est M x T (fun t => Z t ω))
    (fun _ k => wt x T k.2 / (Fintype.card U : ℝ))

omit [DecidableEq U] in
/-- **Exact variance with noise.** Under [any design](hyp:D) with [independent noise of mean zero
and variance `σ²`](hyp:ν), [`Var[estObs] = Var[est] + (σ²/n) Σ_t w_t²`](goal). -/
theorem var_estObs (M : Model U) (x : ℕ → ℝ) (T : ℕ) (ν : Noise (U × Fin (T + 1)) E) :
    Var[fun p => estObs M x T (fun t => Z t p.1) (fun k => ν.ε k p.2); joint D ν]
      = D.Var (fun ω => est M x T (fun t => Z t ω))
        + ν.σ2 / (Fintype.card U : ℝ) * ∑ t ∈ range (T + 1), wt x T t ^ 2 := by
  simp only [estObs_eq]
  rw [variance_joint D ν (fun ω => est M x T (fun t => Z t ω))
    (fun k => wt x T k.2 / (Fintype.card U : ℝ))]
  congr 1
  rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range (fun t => wt x T t ^ 2),
    Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (Fintype.card U) with hn | hn
  · simp [hn]
  · have hn' : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp

omit [DecidableEq U] in
lemma memLp_estObs (M : Model U) (x : ℕ → ℝ) (T : ℕ) (ν : Noise (U × Fin (T + 1)) E) :
    MemLp (fun p : Ω × E => estObs M x T (fun t => Z t p.1) (fun k => ν.ε k p.2)) 2
      (joint D ν) := by
  simp only [estObs_eq]
  exact memLp_joint D ν (fun ω => est M x T (fun t => Z t ω))
    (fun k => wt x T k.2 / (Fintype.card U : ℝ))

/-- **Theorem `thm:ga_bern_var`, unbiasedness with noise.** Under [the staggered Bernoulli design
with schedule `p`](hyp:P), [distinct probabilities](hyp:hx), [a model of degree at most
`β ≤ T`](hyp:hβ,hβT) and [independent mean-zero noise](hyp:ν), [the estimator on the noisy
outcomes is unbiased for the TTE](goal). -/
theorem unbiased_bernoulli_obs {T : ℕ} (ν : Noise (U × Fin (T + 1)) E) (P : Schedule T)
    (hx : Distinct P.p T) (M : Model U) {β : ℕ} (hβ : M.HasDegree β) (hβT : β ≤ T) :
    ∫ p, estObs M P.p T (fun t => treat t p.1) (fun k => ν.ε k p.2) ∂(joint (P.design U) ν)
      = M.tte := by
  rw [E_estObs (P.design U) (fun t s => treat t s) M P.p T ν]
  exact unbiased_bernoulli P hx M hβ hβT

end Estimator

/-- [`Σ_t w_t² ≤ 4(T + 1) Δ^{−2T}`](goal) under [the hypotheses of
`abs_wt_le`](hyp:hΔ,hgap,h0,h1). -/
theorem sum_wt_sq_le {x : ℕ → ℝ} {T : ℕ} {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ t < T, x t + Δ ≤ x (t + 1)) (h0 : ∀ t ≤ T, 0 ≤ x t) (h1 : ∀ t ≤ T, x t ≤ 1) :
    ∑ t ∈ range (T + 1), wt x T t ^ 2 ≤ 4 * (T + 1) / Δ ^ (2 * T) := by
  calc ∑ t ∈ range (T + 1), wt x T t ^ 2 ≤ ∑ _t ∈ range (T + 1), (2 / Δ ^ T) ^ 2 := by
        refine Finset.sum_le_sum fun t ht => ?_
        have h := abs_wt_le hΔ hgap h0 h1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = 4 * (T + 1) / Δ ^ (2 * T) := by
        rw [Finset.sum_const, card_range, nsmul_eq_mul, div_pow, pow_mul']
        push_cast
        ring

/-- `σ²/n ≥ 0`; for an empty population this is `σ²/0 = 0`. -/
lemma Noise.σ2_div_card_nonneg {E : Type*} [MeasurableSpace E] {T : ℕ}
    (ν : Noise (U × Fin (T + 1)) E) : 0 ≤ ν.σ2 / (Fintype.card U : ℝ) := by
  rcases isEmpty_or_nonempty U with h | h
  · simp
  · exact div_nonneg ν.σ2_nonneg (Nat.cast_nonneg _)

/-- **Theorem `thm:ga_bern_var`, variance with noise.** Under the hypotheses of
`var_bernoulli_le` and [independent noise of variance `σ²`](hyp:ν), [`Var ≤ 4(T + 1)²
d_in d_out Y_max²/(n Δ^{2T}) + 4(T + 1) σ²/(n Δ^{2T})`](goal). -/
theorem var_bernoulli_obs_le {E : Type*} [MeasurableSpace E] {T : ℕ}
    (ν : Noise (U × Fin (T + 1)) E) (P : Schedule T) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ t < T, P.p t + Δ ≤ P.p (t + 1)) (M : Model U) {N : U → Finset U}
    (hN : M.Supported N) {dIn dOut : ℕ} (hin : ∀ i, (N i).card ≤ dIn)
    (hout : ∀ j, (univ.filter fun i => j ∈ N i).card ≤ dOut) {Y : ℝ}
    (hY : ∀ i, M.absSum i ≤ Y) :
    Var[fun p => estObs M P.p T (fun t => treat t p.1) (fun k => ν.ε k p.2);
        joint (P.design U) ν]
      ≤ 4 * (T + 1) ^ 2 * (dIn * dOut) * Y ^ 2 / ((Fintype.card U : ℝ) * Δ ^ (2 * T))
        + 4 * (T + 1) * ν.σ2 / ((Fintype.card U : ℝ) * Δ ^ (2 * T)) := by
  rw [var_estObs (P.design U) (fun t s => treat t s) M P.p T ν]
  refine add_le_add (var_bernoulli_le P hΔ hgap M hN hin hout hY) ?_
  have h := sum_wt_sq_le hΔ hgap (fun t _ => P.p_nonneg t) (fun t ht => P.p_le_one ht)
  calc ν.σ2 / (Fintype.card U : ℝ) * ∑ t ∈ range (T + 1), wt P.p T t ^ 2
      ≤ ν.σ2 / (Fintype.card U : ℝ) * (4 * (T + 1) / Δ ^ (2 * T)) :=
        mul_le_mul_of_nonneg_left h ν.σ2_div_card_nonneg
    _ = 4 * (T + 1) * ν.σ2 / ((Fintype.card U : ℝ) * Δ ^ (2 * T)) := by
        rw [div_mul_div_comm]; ring

end CortezEichhornYu
