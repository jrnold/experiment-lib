/-
Cortez, Eichhorn & Yu (arXiv:2205.14552v4), §2 and Appendix A: observation noise.

The paper observes `Y^obs_{i,t} = Y_i(z^t) + ε_{i,t}` with `ε_{i,t}` iid `N(0, σ²)`, independent
of the design. Only the mean and variance of the noise enter, so the noise here is any finite
law (`η`, a design on a finite type, read through `e`) with mean zero and variance `σ²`.
**The noise theorems are proved for such finite-support laws, not for Gaussian noise**: a
Gaussian is not a `FiniteDesign`. The formulas are the same, since only the first two moments
and independence are used. The
joint law draws the assignment from any design `D` and then independent noise for every
unit-stage pair (`joint`, Causalean's two-stage `compoundCore` through `mixDesign`).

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
public import ExperimentLib.Core.Design.MixtureDesign

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib

set_option linter.unusedSectionVars false

namespace CortezEichhornYu

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- [Observation noise](goal): [a finite noise law](hyp:η) read through [a real value](hyp:e)
with [mean zero](hyp:mean) and [variance `σ²`](hyp:var). -/
structure Noise (E : Type*) [Fintype E] where
  /-- The finite noise law. -/
  η : FiniteDesign E
  /-- The real value read off each noise outcome. -/
  e : E → ℝ
  /-- The noise variance `σ²`. -/
  σ2 : ℝ
  mean : η.E e = 0
  var : η.Var e = σ2

variable {E : Type*} [Fintype E]

/-- The [independent noise for every unit and stage](goal) of [a noise law](hyp:ν) over [`T + 1`
stages](hyp:T). -/
noncomputable def Noise.field (ν : Noise E) (U : Type*) [Fintype U] [DecidableEq U] (T : ℕ) :
    FiniteDesign (U × Fin (T + 1) → E) :=
  prodDesign fun _ => ν.η

/-- The [joint law of assignment and noise](goal): [a design](hyp:D), then [independent
noise](hyp:ν). -/
noncomputable def joint {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (ν : Noise E) (T : ℕ) :
    FiniteDesign (Ω × (U × Fin (T + 1) → E)) :=
  mixDesign D fun _ => ν.field U T

/-- The [estimate from noisy observations](goal) `Σ_t w_t (1/n) Σ_i (Y_i(z^t) + ε_{i,t})` for
[the model](hyp:M), [nodes](hyp:x,T), [stage assignments](hyp:z), [the noise value](hyp:e) and
[a noise draw](hyp:ε). -/
noncomputable def estObs (M : Model U) (x : ℕ → ℝ) (T : ℕ) (z : ℕ → U → Bool) (e : E → ℝ)
    (ε : U × Fin (T + 1) → E) : ℝ :=
  ∑ t : Fin (T + 1), wt x T t * ((1 / (Fintype.card U : ℝ)) * ∑ i, (M.Y i (z t) + e (ε (i, t))))

omit [DecidableEq U] [Fintype E] in
/-- [The noisy estimate is the noiseless one plus a linear combination of the noise](goal). -/
theorem estObs_eq (M : Model U) (x : ℕ → ℝ) (T : ℕ) (z : ℕ → U → Bool) (e : E → ℝ)
    (ε : U × Fin (T + 1) → E) :
    estObs M x T z e ε = est M x T z
      + ∑ k : U × Fin (T + 1), wt x T k.2 / (Fintype.card U : ℝ) * e (ε k) := by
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

variable {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (Z : ℕ → Ω → U → Bool) (ν : Noise E)

lemma E_noise_lin (T : ℕ) (c : U × Fin (T + 1) → ℝ) :
    (ν.field U T).E (fun ε => ∑ k, c k * ν.e (ε k)) = 0 := by
  unfold Noise.field
  rw [FiniteDesign.E_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_prod_apply (fun _ => ν.η) k ν.e, ν.mean, mul_zero]

lemma Var_noise_lin (T : ℕ) (a : ℝ) (c : U × Fin (T + 1) → ℝ) :
    (ν.field U T).Var (fun ε => a + ∑ k, c k * ν.e (ε k)) = ∑ k, c k ^ 2 * ν.σ2 := by
  have h : (ν.field U T).Var (fun ε => a + ∑ k, c k * ν.e (ε k))
      = (ν.field U T).Var (fun ε => ∑ k, c k * ν.e (ε k)) := by
    unfold FiniteDesign.Var
    rw [FiniteDesign.E_add, FiniteDesign.E_const]
    refine (ν.field U T).E_congr fun ε => ?_
    ring
  rw [h]
  unfold Noise.field
  rw [FiniteDesign.Var_prod_linear_comb (fun _ => ν.η) c (fun _ => ν.e)]
  simp only [ν.var]

/-- **The noise does not move the mean.** Under [any design](hyp:D) with [mean-zero
noise](hyp:ν), [`E[estObs] = E[est]`](goal). -/
theorem E_estObs (M : Model U) (x : ℕ → ℝ) (T : ℕ) :
    (joint D ν T).E (fun ωε => estObs M x T (fun t => Z t ωε.1) ν.e ωε.2)
      = D.E (fun ω => est M x T (fun t => Z t ω)) := by
  unfold joint
  rw [E_mixDesign]
  refine D.E_congr fun ω => ?_
  simp only [estObs_eq]
  rw [FiniteDesign.E_add, FiniteDesign.E_const]
  have := E_noise_lin (U := U) ν T (fun k => wt x T k.2 / (Fintype.card U : ℝ))
  rw [this, add_zero]

/-- **Exact variance with noise.** Under [any design](hyp:D) with [independent noise of mean zero
and variance `σ²`](hyp:ν), [`Var[estObs] = Var[est] + (σ²/n) Σ_t w_t²`](goal). -/
theorem var_estObs (M : Model U) (x : ℕ → ℝ) (T : ℕ) :
    (joint D ν T).Var (fun ωε => estObs M x T (fun t => Z t ωε.1) ν.e ωε.2)
      = D.Var (fun ω => est M x T (fun t => Z t ω))
        + ν.σ2 / (Fintype.card U : ℝ) * ∑ t ∈ range (T + 1), wt x T t ^ 2 := by
  unfold joint
  rw [var_mixDesign]
  have hcond : ∀ ω, (ν.field U T).E (fun ε => estObs M x T (fun t => Z t ω) ν.e ε)
      = est M x T (fun t => Z t ω) := by
    intro ω
    simp only [estObs_eq]
    rw [FiniteDesign.E_add, FiniteDesign.E_const,
      E_noise_lin ν T (fun k => wt x T k.2 / (Fintype.card U : ℝ)), add_zero]
  have hvar : ∀ ω, (ν.field U T).Var (fun ε => estObs M x T (fun t => Z t ω) ν.e ε)
      = ν.σ2 / (Fintype.card U : ℝ) * ∑ t ∈ range (T + 1), wt x T t ^ 2 := by
    intro ω
    simp only [estObs_eq]
    rw [Var_noise_lin ν T _ (fun k => wt x T k.2 / (Fintype.card U : ℝ)),
      Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range (fun t => wt x T t ^ 2),
      Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos (Fintype.card U) with hn | hn
    · simp [hn]
    · have hn' : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
  simp only [hcond, hvar, FiniteDesign.E_const]
  ring

/-- **Theorem `thm:ga_bern_var`, unbiasedness with noise.** -/
theorem unbiased_bernoulli_obs {T : ℕ} (P : Schedule T) (hx : Distinct P.p T) (M : Model U)
    {β : ℕ} (hβ : M.HasDegree β) (hβT : β ≤ T) :
    (joint (P.design U) ν T).E (fun sε => estObs M P.p T (fun t => treat t sε.1) ν.e sε.2)
      = M.tte := by
  rw [E_estObs (P.design U) (fun t s => treat t s) ν M P.p T]
  exact unbiased_bernoulli P hx M hβ hβT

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

/-- **Theorem `thm:ga_bern_var`, variance with noise.** Under the hypotheses of
`var_bernoulli_le` and [independent noise of variance `σ² ≥ 0`](hyp:ν,hσ), [`Var ≤ 4(T + 1)²
d_in d_out Y_max²/(n Δ^{2T}) + 4(T + 1) σ²/(n Δ^{2T})`](goal). -/
theorem var_bernoulli_obs_le {T : ℕ} (P : Schedule T) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ t < T, P.p t + Δ ≤ P.p (t + 1)) (M : Model U) {N : U → Finset U}
    (hN : M.Supported N) {dIn dOut : ℕ} (hin : ∀ i, (N i).card ≤ dIn)
    (hout : ∀ j, (univ.filter fun i => j ∈ N i).card ≤ dOut) {Y : ℝ}
    (hY : ∀ i, M.absSum i ≤ Y) (hσ : 0 ≤ ν.σ2) :
    (joint (P.design U) ν T).Var (fun sε => estObs M P.p T (fun t => treat t sε.1) ν.e sε.2)
      ≤ 4 * (T + 1) ^ 2 * (dIn * dOut) * Y ^ 2 / ((Fintype.card U : ℝ) * Δ ^ (2 * T))
        + 4 * (T + 1) * ν.σ2 / ((Fintype.card U : ℝ) * Δ ^ (2 * T)) := by
  rw [var_estObs (P.design U) (fun t s => treat t s) ν M P.p T]
  refine add_le_add (var_bernoulli_le P hΔ hgap M hN hin hout hY) ?_
  have h := sum_wt_sq_le hΔ hgap (fun t _ => P.p_nonneg t) (fun t ht => P.p_le_one ht)
  have hn : (0 : ℝ) ≤ Fintype.card U := Nat.cast_nonneg _
  calc ν.σ2 / (Fintype.card U : ℝ) * ∑ t ∈ range (T + 1), wt P.p T t ^ 2
      ≤ ν.σ2 / (Fintype.card U : ℝ) * (4 * (T + 1) / Δ ^ (2 * T)) :=
        mul_le_mul_of_nonneg_left h (div_nonneg hσ hn)
    _ = 4 * (T + 1) * ν.σ2 / ((Fintype.card U : ℝ) * Δ ^ (2 * T)) := by
        rw [div_mul_div_comm]; ring

end CortezEichhornYu
