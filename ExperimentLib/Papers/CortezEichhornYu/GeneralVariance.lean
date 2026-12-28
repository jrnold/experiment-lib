/-
Cortez, Eichhorn & Yu (arXiv:2205.14552v4), Appendix A: Lemma `eq:gen_var_bound` in general.

The estimator is `(1/n) Σ_i Σ_{t ≤ T} α_{i,t} (Y_i(z^t) + ε_{i,t})` with arbitrary deterministic
weights `|α_{i,t}| ≤ a`, under any design whose monomial covariances are at most `B₁` in absolute
value for intersecting sets and `B₂` for disjoint sets, both of size at most `β`.

* `genEst`: the estimator. `genEst_eq`: it is its noiseless part plus a linear combination of the
  noise.
* `var_genEst_noiseless_le`: `Var ≤ a² (T + 1)² Y² (d_in d_out/n · max B₁ B₂ + B₂)`.
* `var_genEst_le` (**Lemma `eq:gen_var_bound`**): with noise,
  `Var ≤ a² (T + 1)² Y² (d_in d_out/n · max B₁ B₂ + B₂) + (T + 1) σ² a²/n`. With `T = β` this is the
  paper's `O(α² β² Y_max² (d²/n max{B₁, B₂} + B₂) + σ² β α²/n)` for `β ≥ 1`. The paper sums over
  `β + 1` stages, so at `β = 0` its display is zero while the noise variance is not.
* `estObs_eq_genEst`: the interpolation estimator is the case `α_{i,t} = w_t`.
-/
module

public import ExperimentLib.Papers.CortezEichhornYu.Noise

@[expose] public section

open scoped BigOperators
open Finset MeasureTheory ProbabilityTheory
open Causalean.Experimentation.DesignBased

set_option linter.unusedSectionVars false

namespace CortezEichhornYu

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The [general weighted estimate](goal) `(1/n) Σ_i Σ_{t ≤ T} α_{i,t} (Y_i(z^t) + ε_{i,t})` for
[the model](hyp:M), [weights that may differ across units and stages](hyp:α), [stage
assignments](hyp:z) and [noise values](hyp:ε). -/
noncomputable def genEst (M : Model U) {T : ℕ} (α : U → Fin (T + 1) → ℝ) (z : ℕ → U → Bool)
    (ε : U × Fin (T + 1) → ℝ) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, ∑ t : Fin (T + 1), α i t * (M.Y i (z t) + ε (i, t))

/-- [The noiseless part](goal) of `genEst`, as a combination of monomials indexed by `(i, t, S)`
with coefficients `α_{i,t} c_{i,S}/n`. -/
noncomputable def genFlat (M : Model U) {T : ℕ} (α : U → Fin (T + 1) → ℝ) (z : ℕ → U → Bool) : ℝ :=
  ∑ k : U × Fin (T + 1) × Finset U,
    (1 / (Fintype.card U : ℝ) * (α k.1 k.2.1 * M.c k.1 k.2.2)) * mono k.2.2 (z k.2.1)

omit [DecidableEq U] in
/-- [The estimate is its noiseless part plus a linear combination of the noise](goal). -/
theorem genEst_eq (M : Model U) {T : ℕ} (α : U → Fin (T + 1) → ℝ) (z : ℕ → U → Bool)
    (ε : U × Fin (T + 1) → ℝ) :
    genEst M α z ε = genFlat M α z
      + ∑ k : U × Fin (T + 1), α k.1 k.2 / (Fintype.card U : ℝ) * ε k := by
  unfold genEst genFlat Model.Y
  simp only [Fintype.sum_prod_type]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun S _ => ?_
    ring
  · ring

omit [DecidableEq U] in
/-- The coefficients of unit `i` have total mass at most `a (T + 1) Y/n`. -/
lemma sum_abs_genCoef_le (M : Model U) {T : ℕ} {α : U → Fin (T + 1) → ℝ} {a : ℝ}
    (hα : ∀ i t, |α i t| ≤ a) {Y : ℝ} (hY : ∀ i, M.absSum i ≤ Y) (i : U) :
    ∑ r : Fin (T + 1) × Finset U, |1 / (Fintype.card U : ℝ) * (α i r.1 * M.c i r.2)|
      ≤ 1 / (Fintype.card U : ℝ) * (a * (T + 1) * Y) := by
  have hA0 : 0 ≤ M.absSum i := Finset.sum_nonneg fun S _ => abs_nonneg _
  have ha0 : 0 ≤ a := (abs_nonneg _).trans (hα i 0)
  rw [Fintype.sum_prod_type]
  calc ∑ t : Fin (T + 1), ∑ S, |1 / (Fintype.card U : ℝ) * (α i t * M.c i S)|
      = ∑ t : Fin (T + 1), 1 / (Fintype.card U : ℝ) * (|α i t| * M.absSum i) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        unfold Model.absSum
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (Fintype.card U : ℝ))]
    _ ≤ ∑ _t : Fin (T + 1), 1 / (Fintype.card U : ℝ) * (a * Y) := by
        refine Finset.sum_le_sum fun t _ => ?_
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hα i t) (hY i) hA0 ha0) (by positivity)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- **Lemma `eq:gen_var_bound`, noiseless part.** Under [any design](hyp:D) of [the stage
assignments](hyp:Z), let [the weights satisfy `|α_{i,t}| ≤ a`](hyp:hα), let the model have
[degree at most `β`](hyp:hβ), [coefficients supported on in-neighbourhoods `N`](hyp:hN) with
[degrees at most `d_in`, `d_out`](hyp:hin,hout), and [coefficient masses at most `Y`](hyp:hY). If
monomials on sets of size at most `β` have covariances at most [`B₁` when the sets
intersect](hyp:hB1) and [`B₂` when they are disjoint](hyp:hB2), then
[`Var ≤ a² (T + 1)² Y² (d_in d_out/n · max B₁ B₂ + B₂)`](goal). -/
theorem var_genEst_noiseless_le {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω)
    (Z : ℕ → Ω → U → Bool) (M : Model U) {T : ℕ} {α : U → Fin (T + 1) → ℝ} {a : ℝ}
    (hα : ∀ i t, |α i t| ≤ a) {N : U → Finset U} (hN : M.Supported N) {β : ℕ}
    (hβ : M.HasDegree β) {B₁ B₂ : ℝ}
    (hB1 : ∀ t ≤ T, ∀ t' ≤ T, ∀ S S' : Finset U, ¬ Disjoint S S' → S.card ≤ β → S'.card ≤ β →
      |D.Cov (fun ω => mono S (Z t ω)) (fun ω => mono S' (Z t' ω))| ≤ B₁)
    (hB2 : ∀ t ≤ T, ∀ t' ≤ T, ∀ S S' : Finset U, Disjoint S S' → S.card ≤ β → S'.card ≤ β →
      |D.Cov (fun ω => mono S (Z t ω)) (fun ω => mono S' (Z t' ω))| ≤ B₂)
    {dIn dOut : ℕ} (hin : ∀ i, (N i).card ≤ dIn)
    (hout : ∀ j, (univ.filter fun i => j ∈ N i).card ≤ dOut) {Y : ℝ}
    (hY : ∀ i, M.absSum i ≤ Y) :
    D.Var (fun ω => genFlat M α (fun t => Z t ω))
      ≤ a ^ 2 * (T + 1) ^ 2 * Y ^ 2 *
          ((dIn * dOut : ℝ) / (Fintype.card U : ℝ) * max B₁ B₂ + B₂) := by
  have hB2' : 0 ≤ B₂ := (abs_nonneg _).trans
    (hB2 0 (Nat.zero_le T) 0 (Nat.zero_le T) ∅ ∅ (by simp) (by simp) (by simp))
  have hm : 0 ≤ max B₁ B₂ := hB2'.trans (le_max_right _ _)
  set n : ℝ := (Fintype.card U : ℝ) with hn
  set f : U × Fin (T + 1) × Finset U → ℝ := fun k =>
    1 / n * (α k.1 k.2.1 * M.c k.1 k.2.2) with hf
  set C : U × Fin (T + 1) × Finset U → U × Fin (T + 1) × Finset U → ℝ := fun k l =>
    D.Cov (fun ω => mono k.2.2 (Z k.2.1 ω)) (fun ω => mono l.2.2 (Z l.2.1 ω)) with hC
  set O : U → U → ℝ := fun i i' => overlap N i i' * max B₁ B₂ + B₂ with hO
  have hov : ∀ i i', 0 ≤ overlap N i i' := by
    intro i i'; unfold overlap; split_ifs <;> norm_num
  have hO0 : ∀ i i', 0 ≤ O i i' := fun i i' =>
    add_nonneg (mul_nonneg (hov i i') hm) hB2'
  have hvar : D.Var (fun ω => genFlat M α (fun t => Z t ω)) = ∑ k, ∑ l, f k * f l * C k l := by
    unfold genFlat
    exact D.Var_linear_comb univ f (fun k ω => mono k.2.2 (Z k.2.1 ω))
  have hterm : ∀ k l, f k * f l * C k l ≤ |f k| * |f l| * O k.1 l.1 := by
    intro k l
    have htk : (k.2.1 : ℕ) ≤ T := Nat.lt_succ_iff.mp k.2.1.isLt
    have htl : (l.2.1 : ℕ) ≤ T := Nat.lt_succ_iff.mp l.2.1.isLt
    by_cases hck : M.c k.1 k.2.2 = 0
    · simp [hf, hck]
    by_cases hcl : M.c l.1 l.2.2 = 0
    · simp [hf, hcl]
    have hSk : k.2.2.card ≤ β := by
      by_contra h; push Not at h; exact hck (hβ _ _ h)
    have hSl : l.2.2.card ≤ β := by
      by_contra h; push Not at h; exact hcl (hβ _ _ h)
    have hCb : |C k l| ≤ O k.1 l.1 := by
      by_cases hS : Disjoint k.2.2 l.2.2
      · refine (hB2 _ htk _ htl _ _ hS hSk hSl).trans ?_
        exact le_add_of_nonneg_left (mul_nonneg (hov _ _) hm)
      · have hdis : ¬ Disjoint (N k.1) (N l.1) := fun h =>
          hS (Finset.disjoint_of_subset_left (hN _ _ hck)
            (Finset.disjoint_of_subset_right (hN _ _ hcl) h))
        refine (hB1 _ htk _ htl _ _ hS hSk hSl).trans ?_
        simp only [hO, overlap, hdis, ↓reduceIte, one_mul]
        exact (le_max_left _ _).trans (le_add_of_nonneg_right hB2')
    calc f k * f l * C k l ≤ |f k * f l * C k l| := le_abs_self _
      _ = |f k| * |f l| * |C k l| := by rw [abs_mul, abs_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hCb (by positivity)
  set Q : ℝ := 1 / n * (a * (T + 1) * Y) with hQ
  have hmass : ∀ i, ∑ r : Fin (T + 1) × Finset U, |f (i, r)| ≤ Q := fun i =>
    sum_abs_genCoef_le M hα hY i
  have hmass0 : ∀ i, 0 ≤ ∑ r : Fin (T + 1) × Finset U, |f (i, r)| := fun i =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hfac := sum_sum_factor (univ : Finset U) (univ : Finset (Fin (T + 1) × Finset U)) f O
  rw [Finset.univ_product_univ] at hfac
  have hOsum : ∑ i : U, ∑ i', O i i' ≤ n * (dIn * dOut) * max B₁ B₂ + n ^ 2 * B₂ := by
    have hi : ∀ i, ∑ i', O i i' ≤ (dIn * dOut : ℝ) * max B₁ B₂ + n * B₂ := by
      intro i
      simp only [hO, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      refine add_le_add (mul_le_mul_of_nonneg_right ?_ hm) le_rfl
      have hc : ∑ i', overlap N i i'
          = ((univ.filter fun i' => ¬ Disjoint (N i) (N i')).card : ℝ) := by
        rw [Finset.card_filter]
        push_cast
        refine Finset.sum_congr rfl fun i' _ => ?_
        unfold overlap
        by_cases h : Disjoint (N i) (N i') <;> simp [h]
      rw [hc]
      exact_mod_cast card_overlap_le N hin hout i
    refine (Finset.sum_le_sum fun i _ => hi i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  calc D.Var (fun ω => genFlat M α (fun t => Z t ω))
      ≤ ∑ k, ∑ l, |f k| * |f l| * O k.1 l.1 := by
        rw [hvar]
        exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hterm k l
    _ ≤ ∑ i : U, ∑ i', O i i' * (Q * Q) := by
        rw [hfac]
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hmass i) (hmass i') (hmass0 i')
          ((hmass0 i).trans (hmass i))) (hO0 i i')
    _ = (Q * Q) * ∑ i : U, ∑ i', O i i' := by
        simp only [← Finset.sum_mul]
        ring
    _ ≤ (Q * Q) * (n * (dIn * dOut) * max B₁ B₂ + n ^ 2 * B₂) :=
        mul_le_mul_of_nonneg_left hOsum (mul_self_nonneg Q)
    _ ≤ _ := by
        rcases Nat.eq_zero_or_pos (Fintype.card U) with h | h
        · have h0 : n = 0 := by rw [hn, h]; simp
          simp only [hQ, h0, div_zero, zero_mul, mul_zero, zero_add]
          positivity
        · have h0 : n ≠ 0 := by rw [hn]; exact_mod_cast h.ne'
          refine le_of_eq ?_
          simp only [hQ]
          field_simp

/-- **Lemma `eq:gen_var_bound`.** Under the hypotheses of `var_genEst_noiseless_le`
([weights](hyp:hα), [support](hyp:hN), [degree](hyp:hβ), [covariance bounds `B₁`,
`B₂`](hyp:hB1,hB2), [network degrees](hyp:hin,hout), [coefficient masses](hyp:hY)) and with
[independent noise of mean zero and variance `σ²`](hyp:ν), [`Var ≤ a² (T + 1)² Y² (d_in d_out/n ·
max B₁ B₂ + B₂) + (T + 1) σ² a²/n`](goal). -/
theorem var_genEst_le {Ω E : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace E] (D : FiniteDesign Ω) (Z : ℕ → Ω → U → Bool) (M : Model U) {T : ℕ}
    (ν : Noise (U × Fin (T + 1)) E) {α : U → Fin (T + 1) → ℝ} {a : ℝ}
    (hα : ∀ i t, |α i t| ≤ a) {N : U → Finset U} (hN : M.Supported N) {β : ℕ}
    (hβ : M.HasDegree β) {B₁ B₂ : ℝ}
    (hB1 : ∀ t ≤ T, ∀ t' ≤ T, ∀ S S' : Finset U, ¬ Disjoint S S' → S.card ≤ β → S'.card ≤ β →
      |D.Cov (fun ω => mono S (Z t ω)) (fun ω => mono S' (Z t' ω))| ≤ B₁)
    (hB2 : ∀ t ≤ T, ∀ t' ≤ T, ∀ S S' : Finset U, Disjoint S S' → S.card ≤ β → S'.card ≤ β →
      |D.Cov (fun ω => mono S (Z t ω)) (fun ω => mono S' (Z t' ω))| ≤ B₂)
    {dIn dOut : ℕ} (hin : ∀ i, (N i).card ≤ dIn)
    (hout : ∀ j, (univ.filter fun i => j ∈ N i).card ≤ dOut) {Y : ℝ}
    (hY : ∀ i, M.absSum i ≤ Y) :
    Var[fun p => genEst M α (fun t => Z t p.1) (fun k => ν.ε k p.2); joint D ν]
      ≤ a ^ 2 * (T + 1) ^ 2 * Y ^ 2 *
          ((dIn * dOut : ℝ) / (Fintype.card U : ℝ) * max B₁ B₂ + B₂)
        + (T + 1) * ν.σ2 * a ^ 2 / (Fintype.card U : ℝ) := by
  simp only [genEst_eq]
  rw [variance_joint D ν (fun ω => genFlat M α (fun t => Z t ω))
    (fun k => α k.1 k.2 / (Fintype.card U : ℝ))]
  refine add_le_add (var_genEst_noiseless_le D Z M hα hN hβ hB1 hB2 hin hout hY) ?_
  rcases Nat.eq_zero_or_pos (Fintype.card U) with hn | hn
  · simp [hn]
  have : Nonempty U := Fintype.card_pos_iff.mp hn
  have hn' : (0 : ℝ) < Fintype.card U := by exact_mod_cast hn
  have hσ := ν.σ2_nonneg
  calc ∑ k : U × Fin (T + 1), (α k.1 k.2 / (Fintype.card U : ℝ)) ^ 2 * ν.σ2
      ≤ ∑ _k : U × Fin (T + 1), (a / (Fintype.card U : ℝ)) ^ 2 * ν.σ2 := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ hσ
        rw [div_pow, div_pow]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hα k.1 k.2) 2
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        field_simp

omit [DecidableEq U] in
/-- [The interpolation estimator is the general one](goal) with `α_{i,t} = w_t`. -/
theorem estObs_eq_genEst (M : Model U) (x : ℕ → ℝ) (T : ℕ) (z : ℕ → U → Bool)
    (ε : U × Fin (T + 1) → ℝ) :
    estObs M x T z ε = genEst M (fun _ t => wt x T t) z ε := by
  unfold estObs genEst
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.mul_sum]
  ring

end CortezEichhornYu
