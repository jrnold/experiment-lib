/-
Cortez, Eichhorn & Yu (arXiv:2205.14552v4), §3: the polynomial-interpolation estimator and its
unbiasedness without network knowledge (the first half of Theorems `thm:ga_bern_var` and
`thm:ga_cr_var`).

* `est M x T z = Σ_{t ≤ T} (ℓ_t(1) − ℓ_t(0)) · (1/n) Σ_i Y_i(z^t)` (eq. `eq:bern_poly`, noiseless;
  observation noise is added in `Noise.lean`). The estimator never reads a graph.
* `E_est`: for any design, `E[est] = (1/n) Σ_i Σ_S c_{i,S} Σ_t w_t E[∏_S z^t]`.
* `unbiased_of_marginals`: the abstract argument. If for every set `S` with `|S| ≤ β` the
  stage-`t` monomial means are `Q_{|S|}(x_t)` for a polynomial `Q_{|S|}` of degree at most `|S|`
  with `Q_{|S|}(1) − Q_{|S|}(0) = [S ≠ ∅]`, then for distinct nodes and `T ≥ β` the estimator
  is unbiased for the TTE. The expected outcome curve `F(x)` is then a polynomial of degree at
  most `β`, and Lagrange interpolation recovers `F(1) − F(0)` exactly.
* `unbiased_bernoulli` (**Theorem `thm:ga_bern_var`, unbiasedness**): under BRD(`p`) with
  distinct `p_0, …, p_T` and a model of degree `β ≤ T`, `E[TTÊ_PI(p)] = TTE`. The paper also
  assumes `p_0 = 0` and `T = β`; neither is needed.
-/
module

public import ExperimentLib.Papers.CortezEichhornYu.Design
public import ExperimentLib.Papers.CortezEichhornYu.Lagrange

@[expose] public section

open scoped BigOperators
open Finset Polynomial
open Causalean.Experimentation.DesignBased

set_option linter.unusedSectionVars false

namespace CortezEichhornYu

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The [polynomial-interpolation estimate](goal) `Σ_{t ≤ T} w_t · (1/n) Σ_i Y_i(z^t)` of [the
model's](hyp:M) TTE from [stage assignments `z^0, …, z^T`](hyp:z) at [nodes `x`](hyp:x,T)
(eq. `eq:bern_poly`). -/
noncomputable def est (M : Model U) (x : ℕ → ℝ) (T : ℕ) (z : ℕ → U → Bool) : ℝ :=
  ∑ t ∈ range (T + 1), wt x T t * ((1 / (Fintype.card U : ℝ)) * ∑ i, M.Y i (z t))

section General

variable {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (Z : ℕ → Ω → U → Bool)

omit [DecidableEq U] in
/-- [The expectation of the estimate](goal) under [any design](hyp:D) of [the stage
assignments](hyp:Z): `(1/n) Σ_i Σ_S c_{i,S} Σ_t w_t E[∏_S z^t]`. -/
theorem E_est (M : Model U) (x : ℕ → ℝ) (T : ℕ) :
    D.E (fun ω => est M x T (fun t => Z t ω))
      = (1 / (Fintype.card U : ℝ)) * ∑ i, ∑ S, M.c i S *
          ∑ t ∈ range (T + 1), wt x T t * D.E (fun ω => mono S (Z t ω)) := by
  unfold est Model.Y
  simp only [FiniteDesign.E_sum, FiniteDesign.E_const_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

/-- **Unbiasedness from polynomial marginals.** Let [the model have degree at most
`β`](hyp:hβ) with [`β ≤ T`](hyp:hβT), and [the nodes be distinct](hyp:hx). Suppose that for
every [set `S` with `|S| ≤ β`](hyp:hmarg) and stage `t ≤ T`, `E[∏_S z^t] = Q_{|S|}(x_t)` for [a
polynomial of degree at most `|S|`](hyp:hQdeg) with [`Q_{|S|}(1) − Q_{|S|}(0) = [S ≠ ∅]`](hyp:hQ).
Then [the estimator is unbiased for the TTE](goal). -/
theorem unbiased_of_marginals (M : Model U) {β T : ℕ} (hβ : M.HasDegree β) (hβT : β ≤ T)
    {x : ℕ → ℝ} (hx : Distinct x T) (Q : ℕ → ℝ[X]) (hQdeg : ∀ m, (Q m).natDegree ≤ m)
    (hQ : ∀ S : Finset U, S.card ≤ β →
      (Q S.card).eval 1 - (Q S.card).eval 0 = if S = ∅ then 0 else 1)
    (hmarg : ∀ t ≤ T, ∀ S : Finset U, S.card ≤ β →
      D.E (fun ω => mono S (Z t ω)) = (Q S.card).eval (x t)) :
    D.E (fun ω => est M x T (fun t => Z t ω)) = M.tte := by
  rw [E_est, Model.tte_eq_coef]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun S _ => ?_
  by_cases hc : M.c i S = 0
  · simp [hc]
  · have hS : S.card ≤ β := by
      by_contra h
      exact hc (hβ i S (by omega))
    have hsum : ∑ t ∈ range (T + 1), wt x T t * D.E (fun ω => mono S (Z t ω))
        = (Q S.card).eval 1 - (Q S.card).eval 0 := by
      rw [← sum_wt_eval hx (Q S.card) ((hQdeg _).trans (hS.trans hβT))]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [hmarg t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)) S hS]
    rw [hsum, hQ S hS]
    split_ifs <;> ring

end General

omit [Fintype U] in
/-- For the monomial `X^m`: `1^m − 0^m = [m ≠ 0]`. -/
lemma pow_one_sub_pow_zero (S : Finset U) :
    (X ^ S.card : ℝ[X]).eval 1 - (X ^ S.card : ℝ[X]).eval 0 = if S = ∅ then 0 else 1 := by
  simp only [eval_pow, eval_X, one_pow]
  by_cases h : S = ∅
  · simp [h]
  · simp only [h, ↓reduceIte]
    rw [zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr h))]
    ring

/-- **Theorem `thm:ga_bern_var`, unbiasedness.** Under [the staggered Bernoulli design with
schedule `p`](hyp:P), [distinct probabilities `p_0, …, p_T`](hyp:hx) and [a model of degree at
most `β`](hyp:hβ) with [`β ≤ T`](hyp:hβT), [`E[TTÊ_PI(p)] = TTE`](goal). The estimator uses no
knowledge of the network. -/
theorem unbiased_bernoulli {T : ℕ} (P : Schedule T) (hx : Distinct P.p T) (M : Model U) {β : ℕ}
    (hβ : M.HasDegree β) (hβT : β ≤ T) :
    (P.design U).E (fun s => est M P.p T (fun t => treat t s)) = M.tte :=
  unbiased_of_marginals (P.design U) (fun t s => treat t s) M hβ hβT hx (fun m => X ^ m)
    (fun m => by simp) (fun S _ => pow_one_sub_pow_zero S)
    (fun t ht S _ => by simpa using P.E_mono S ht)

end CortezEichhornYu
