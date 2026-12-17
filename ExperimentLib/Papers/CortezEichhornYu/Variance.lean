/-
Cortez, Eichhorn & Yu (arXiv:2205.14552v4), Appendix A: the exact variance of the
polynomial-interpolation estimator under BRD(`p`), and the variance bound of Theorem
`thm:ga_bern_var` (noiseless part; noise is added in `Noise.lean`).

* `cov_mono`: `Cov(∏_S z^t, ∏_{S'} z^{t'}) = p_{min}^{|S∩S'|} p_t^{|S\S'|} p_{t'}^{|S'\S|} −
  p_t^{|S|} p_{t'}^{|S'|}`; `cov_mono_disjoint`: zero for disjoint sets (independence across
  units); `abs_cov_mono_le`: at most one in absolute value.
* `est_eq_flat`, `var_est_eq` (**exact variance**): the estimator is a linear combination of
  monomials indexed by `(i, t, S)` with coefficients `w_t c_{i,S}/n`, so
  `Var = Σ_{(i,t,S)} Σ_{(i',t',S')} (w_t c_{i,S}/n)(w_{t'} c_{i',S'}/n) Cov(…)`.
* `var_est_le` (Lemma `eq:gen_var_bound` with `B₁ = 1`, `B₂ = 0`): with coefficients
  supported on in-neighbourhoods `N`,
  `Var ≤ (1/n²)(Σ_t |w_t|)² Σ_{i,i' : N_i ∩ N_{i'} ≠ ∅} A_i A_{i'}`, `A_i = Σ_S |c_{i,S}|`.
* `card_overlap_le`: `|M_i| = |{i' : N_i ∩ N_{i'} ≠ ∅}| ≤ d_in d_out` (the paper's `≤ d²`).
* `var_est_le_deg`: `Var ≤ (Σ_t |w_t|)² Y_max² d_in d_out / n`.
* `var_bernoulli_le` (**Theorem `thm:ga_bern_var`, variance**, explicit constant): for
  probabilities in `[0, 1]` with consecutive gaps at least `Δ > 0`,
  `Var[TTÊ_PI(p)] ≤ 4 (T + 1)² d_in d_out Y_max² / (n Δ^{2T})`, the paper's
  `O(d² β² Y_max² Δ^{−2β}/n)` with `T = β`.
-/
module

public import ExperimentLib.Papers.CortezEichhornYu.Unbiased

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

set_option linter.unusedSectionVars false

namespace CortezEichhornYu

variable {U : Type*} [Fintype U] [DecidableEq U]

namespace Schedule

variable {T : ℕ} (P : Schedule T)

/-- **Covariance of two monomials.** For [stages `t, t' ≤ T`](hyp:ht,ht') and [sets
`S, S'`](hyp:S,S'), [the covariance of `∏_S z^t` and `∏_{S'} z^{t'}`](goal) is
`p_{min}^{|S∩S'|} p_t^{|S\S'|} p_{t'}^{|S'\S|} − p_t^{|S|} p_{t'}^{|S'|}`. -/
theorem cov_mono (S S' : Finset U) {t t' : ℕ} (ht : t ≤ T) (ht' : t' ≤ T) :
    (P.design U).Cov (fun s => mono S (treat t s)) (fun s => mono S' (treat t' s))
      = P.p (min t t') ^ (S ∩ S').card * P.p t ^ (S \ S').card * P.p t' ^ (S' \ S).card
        - P.p t ^ S.card * P.p t' ^ S'.card := by
  rw [FiniteDesign.Cov_eq, P.E_mono_mul S S' ht ht', P.E_mono S ht, P.E_mono S' ht']

/-- [Monomials on disjoint sets are uncorrelated](goal) when [the sets are
disjoint](hyp:h), at [any stages `t, t' ≤ T`](hyp:ht,ht'). -/
theorem cov_mono_disjoint {S S' : Finset U} (h : Disjoint S S') {t t' : ℕ} (ht : t ≤ T)
    (ht' : t' ≤ T) :
    (P.design U).Cov (fun s => mono S (treat t s)) (fun s => mono S' (treat t' s)) = 0 := by
  rw [P.cov_mono S S' ht ht', Finset.disjoint_iff_inter_eq_empty.mp h,
    Finset.sdiff_eq_self_of_disjoint h, Finset.sdiff_eq_self_of_disjoint h.symm]
  simp

end Schedule

/-- [Two `[0, 1]`-valued statistics have covariance at most one in absolute value](goal), under
[any design](hyp:D). -/
lemma abs_cov_le_one {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) {X Y : Ω → ℝ}
    (hX0 : ∀ ω, 0 ≤ X ω) (hX1 : ∀ ω, X ω ≤ 1) (hY0 : ∀ ω, 0 ≤ Y ω) (hY1 : ∀ ω, Y ω ≤ 1) :
    |D.Cov X Y| ≤ 1 := by
  rw [FiniteDesign.Cov_eq]
  have a0 : 0 ≤ D.E (fun ω => X ω * Y ω) := D.E_nonneg fun ω => mul_nonneg (hX0 ω) (hY0 ω)
  have a1 : D.E (fun ω => X ω * Y ω) ≤ 1 :=
    D.E_le_one fun ω => by nlinarith [hX0 ω, hX1 ω, hY0 ω, hY1 ω]
  have b0 : 0 ≤ D.E X := D.E_nonneg hX0
  have b1 : D.E X ≤ 1 := D.E_le_one hX1
  have c0 : 0 ≤ D.E Y := D.E_nonneg hY0
  have c1 : D.E Y ≤ 1 := D.E_le_one hY1
  have d1 : D.E X * D.E Y ≤ 1 := by nlinarith
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg b0 c0]

omit [Fintype U] [DecidableEq U] in
lemma abs_cov_mono_le {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (S S' : Finset U)
    (z z' : Ω → U → Bool) :
    |D.Cov (fun ω => mono S (z ω)) (fun ω => mono S' (z' ω))| ≤ 1 :=
  abs_cov_le_one D (fun _ => mono_nonneg _ _) (fun _ => mono_le_one _ _)
    (fun _ => mono_nonneg _ _) (fun _ => mono_le_one _ _)

/-- The index set `(i, t, S)` of the estimator's monomials. -/
def idx (U : Type*) [Fintype U] (T : ℕ) : Finset (U × ℕ × Finset U) :=
  univ ×ˢ (range (T + 1) ×ˢ univ)

/-- The [coefficient](goal) `w_t c_{i,S}/n` of [the monomial `(i, t, S)`](hyp:k). -/
noncomputable def coef (M : Model U) (x : ℕ → ℝ) (T : ℕ) (k : U × ℕ × Finset U) : ℝ :=
  wt x T k.2.1 / (Fintype.card U : ℝ) * M.c k.1 k.2.2

omit [DecidableEq U] in
/-- [The estimator is the linear combination](goal) `Σ_{(i,t,S)} (w_t c_{i,S}/n) ∏_S z^t`. -/
theorem est_eq_flat (M : Model U) (x : ℕ → ℝ) (T : ℕ) (z : ℕ → U → Bool) :
    est M x T z = ∑ k ∈ idx U T, coef M x T k * mono k.2.2 (z k.2.1) := by
  unfold est Model.Y idx coef
  simp only [Finset.sum_product, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ =>
    Finset.sum_congr rfl fun S _ => ?_
  ring

omit [DecidableEq U] in
/-- **Exact variance** of the estimator under [any design](hyp:D) of [the stage
assignments](hyp:Z): [`Var = Σ_k Σ_l a_k a_l Cov(∏_{S_k} z^{t_k}, ∏_{S_l} z^{t_l})`](goal) with
`a_{(i,t,S)} = w_t c_{i,S}/n`. -/
theorem var_est_eq {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (Z : ℕ → Ω → U → Bool)
    (M : Model U) (x : ℕ → ℝ) (T : ℕ) :
    D.Var (fun ω => est M x T (fun t => Z t ω))
      = ∑ k ∈ idx U T, ∑ l ∈ idx U T, coef M x T k * coef M x T l *
          D.Cov (fun ω => mono k.2.2 (Z k.2.1 ω)) (fun ω => mono l.2.2 (Z l.2.1 ω)) := by
  rw [D.Var_congr (fun ω => est_eq_flat M x T (fun t => Z t ω))]
  exact D.Var_linear_comb (idx U T) (coef M x T) (fun k ω => mono k.2.2 (Z k.2.1 ω))

/-- The [overlap indicator](goal) `[N_i ∩ N_{i'} ≠ ∅]` for [in-neighbourhoods](hyp:N). -/
def overlap (N : U → Finset U) (i i' : U) : ℝ := if Disjoint (N i) (N i') then 0 else 1

omit [DecidableEq U] in
lemma sum_abs_coef (M : Model U) (x : ℕ → ℝ) (T : ℕ) (i : U) :
    ∑ r ∈ range (T + 1) ×ˢ (univ : Finset (Finset U)), |coef M x T (i, r)|
      = (1 / (Fintype.card U : ℝ)) * (∑ t ∈ range (T + 1), |wt x T t|) * M.absSum i := by
  unfold coef Model.absSum
  rw [Finset.sum_product]
  calc ∑ t ∈ range (T + 1), ∑ S, |wt x T (i, t, S).2.1 / (Fintype.card U : ℝ)
         * M.c (i, t, S).1 (i, t, S).2.2|
      = ∑ t ∈ range (T + 1), ∑ S, (1 / (Fintype.card U : ℝ) * |wt x T t|) * |M.c i S| := by
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun S _ => ?_
        rw [abs_mul, abs_div, Nat.abs_cast]
        ring
    _ = ∑ t ∈ range (T + 1), (1 / (Fintype.card U : ℝ) * |wt x T t|) * ∑ S, |M.c i S| := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
    _ = (∑ t ∈ range (T + 1), 1 / (Fintype.card U : ℝ) * |wt x T t|) * ∑ S, |M.c i S| := by
        rw [Finset.sum_mul]
    _ = _ := by rw [← Finset.mul_sum]

/-- Factor a double sum over `s × t` through the first coordinate. -/
lemma sum_sum_factor {ι R : Type*} (s : Finset ι) (t : Finset R) (f : ι × R → ℝ)
    (B : ι → ι → ℝ) :
    ∑ k ∈ s ×ˢ t, ∑ l ∈ s ×ˢ t, |f k| * |f l| * B k.1 l.1
      = ∑ i ∈ s, ∑ i' ∈ s, B i i' * (∑ r ∈ t, |f (i, r)|) * (∑ r ∈ t, |f (i', r)|) := by
  rw [Finset.sum_product]
  simp only [Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r' _ => ?_
  ring

/-- **Lemma `eq:gen_var_bound` for a design with independent units.** Suppose [the model's
coefficients are supported on the in-neighbourhoods `N`](hyp:hN), [monomials on disjoint sets
are uncorrelated](hyp:hcov0) at all stages `t, t' ≤ T`. Then [`Var ≤ (1/n²)(Σ_t |w_t|)² Σ_{i,i'}
[N_i ∩ N_{i'} ≠ ∅] A_i A_{i'}`](goal). The covariance bound `|Cov| ≤ 1` holds for any design
(`abs_cov_mono_le`). -/
theorem var_est_le {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (Z : ℕ → Ω → U → Bool)
    (M : Model U) (x : ℕ → ℝ) (T : ℕ) {N : U → Finset U} (hN : M.Supported N)
    (hcov0 : ∀ t ≤ T, ∀ t' ≤ T, ∀ S S' : Finset U, Disjoint S S' →
      D.Cov (fun ω => mono S (Z t ω)) (fun ω => mono S' (Z t' ω)) = 0) :
    D.Var (fun ω => est M x T (fun t => Z t ω))
      ≤ (1 / (Fintype.card U : ℝ)) ^ 2 * (∑ t ∈ range (T + 1), |wt x T t|) ^ 2 *
          ∑ i, ∑ i', overlap N i i' * M.absSum i * M.absSum i' := by
  rw [var_est_eq]
  set a := coef M x T with ha
  set C : (U × ℕ × Finset U) → (U × ℕ × Finset U) → ℝ := fun k l =>
    D.Cov (fun ω => mono k.2.2 (Z k.2.1 ω)) (fun ω => mono l.2.2 (Z l.2.1 ω))
  -- each term is bounded by |a_k| |a_l| [N_i ∩ N_{i'} ≠ ∅]
  have hterm : ∀ k ∈ idx U T, ∀ l ∈ idx U T,
      a k * a l * C k l ≤ |a k| * |a l| * overlap N k.1 l.1 := by
    intro k hk l hl
    have htk : k.2.1 ≤ T := by
      simp [idx] at hk; omega
    have htl : l.2.1 ≤ T := by
      simp [idx] at hl; omega
    by_cases hdis : Disjoint (N k.1) (N l.1)
    · have h0 : a k * a l * C k l = 0 := by
        by_cases hck : M.c k.1 k.2.2 = 0
        · simp [a, coef, hck]
        by_cases hcl : M.c l.1 l.2.2 = 0
        · simp [a, coef, hcl]
        have hS : Disjoint k.2.2 l.2.2 :=
          Finset.disjoint_of_subset_left (hN _ _ hck)
            (Finset.disjoint_of_subset_right (hN _ _ hcl) hdis)
        simp [C, hcov0 _ htk _ htl _ _ hS]
      simp only [h0, overlap, hdis, ↓reduceIte, mul_zero, le_refl]
    · simp only [overlap, hdis, ↓reduceIte, mul_one]
      calc a k * a l * C k l ≤ |a k * a l * C k l| := le_abs_self _
        _ = |a k| * |a l| * |C k l| := by rw [abs_mul, abs_mul]
        _ ≤ |a k| * |a l| * 1 :=
            mul_le_mul_of_nonneg_left (abs_cov_mono_le D _ _ _ _) (by positivity)
        _ = |a k| * |a l| := mul_one _
  refine (Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun l hl => hterm k hk l hl).trans
    (le_of_eq ?_)
  -- factor the double sum through units
  rw [idx, sum_sum_factor, ha]
  simp only [sum_abs_coef]
  set W := ∑ t ∈ range (T + 1), |wt x T t|
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  ring

/-- [`|M_i| ≤ d_in d_out`](goal): the units whose [in-neighbourhood](hyp:N) meets `N_i` number
at most [the maximum in-degree](hyp:hin) times [the maximum out-degree](hyp:hout). -/
theorem card_overlap_le (N : U → Finset U) {dIn dOut : ℕ} (hin : ∀ i, (N i).card ≤ dIn)
    (hout : ∀ j, (univ.filter fun i => j ∈ N i).card ≤ dOut) (i : U) :
    (univ.filter fun i' => ¬ Disjoint (N i) (N i')).card ≤ dIn * dOut := by
  have hsub : (univ.filter fun i' => ¬ Disjoint (N i) (N i'))
      ⊆ (N i).biUnion fun j => univ.filter fun i' => j ∈ N i' := by
    intro i' hi'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi'
    obtain ⟨j, hj1, hj2⟩ := Finset.not_disjoint_iff.mp hi'
    exact Finset.mem_biUnion.mpr ⟨j, hj1, by simp [hj2]⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ N i, (univ.filter fun i' => j ∈ N i').card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ N i, dOut := Finset.sum_le_sum fun j _ => hout j
    _ = (N i).card * dOut := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ dIn * dOut := Nat.mul_le_mul_right _ (hin i)

/-- [`Σ_{i,i'} [N_i ∩ N_{i'} ≠ ∅] A_i A_{i'} ≤ n d_in d_out Y²`](goal) for [coefficient masses
at most `Y`](hyp:hY) and [degree bounds](hyp:hin,hout). -/
theorem sum_overlap_le (M : Model U) (N : U → Finset U) {dIn dOut : ℕ}
    (hin : ∀ i, (N i).card ≤ dIn) (hout : ∀ j, (univ.filter fun i => j ∈ N i).card ≤ dOut)
    {Y : ℝ} (hY : ∀ i, M.absSum i ≤ Y) :
    ∑ i, ∑ i', overlap N i i' * M.absSum i * M.absSum i'
      ≤ (Fintype.card U : ℝ) * (dIn * dOut) * Y ^ 2 := by
  have hA0 : ∀ i, 0 ≤ M.absSum i := fun i => Finset.sum_nonneg fun S _ => abs_nonneg _
  have hY0 : ∀ i, 0 ≤ Y := fun i => (hA0 i).trans (hY i)
  calc ∑ i, ∑ i', overlap N i i' * M.absSum i * M.absSum i'
      ≤ ∑ i : U, ∑ i', overlap N i i' * Y ^ 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => ?_
        have ho : 0 ≤ overlap N i i' := by unfold overlap; split_ifs <;> norm_num
        rw [mul_assoc, sq]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hY i) (hY i') (hA0 i') (hY0 i)) ho
    _ = ∑ i : U, ((univ.filter fun i' => ¬ Disjoint (N i) (N i')).card : ℝ) * Y ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_mul]
        congr 1
        unfold overlap
        rw [Finset.card_filter]
        push_cast
        refine Finset.sum_congr rfl fun i' _ => ?_
        split_ifs <;> simp_all
    _ ≤ ∑ _i : U, ((dIn * dOut : ℕ) : ℝ) * Y ^ 2 := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact_mod_cast card_overlap_le N hin hout i
    _ = (Fintype.card U : ℝ) * (dIn * dOut) * Y ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; push_cast; ring

/-- [`Var ≤ (Σ_t |w_t|)² Y² d_in d_out / n`](goal) under [the hypotheses of
`var_est_le`](hyp:hN,hcov0) with [degree bounds](hyp:hin,hout) and [coefficient masses at most
`Y`](hyp:hY). -/
theorem var_est_le_deg {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (Z : ℕ → Ω → U → Bool)
    (M : Model U) (x : ℕ → ℝ) (T : ℕ) {N : U → Finset U} (hN : M.Supported N)
    (hcov0 : ∀ t ≤ T, ∀ t' ≤ T, ∀ S S' : Finset U, Disjoint S S' →
      D.Cov (fun ω => mono S (Z t ω)) (fun ω => mono S' (Z t' ω)) = 0)
    {dIn dOut : ℕ} (hin : ∀ i, (N i).card ≤ dIn)
    (hout : ∀ j, (univ.filter fun i => j ∈ N i).card ≤ dOut) {Y : ℝ}
    (hY : ∀ i, M.absSum i ≤ Y) :
    D.Var (fun ω => est M x T (fun t => Z t ω))
      ≤ (∑ t ∈ range (T + 1), |wt x T t|) ^ 2 * Y ^ 2 * (dIn * dOut) /
          (Fintype.card U : ℝ) := by
  refine (var_est_le D Z M x T hN hcov0).trans ?_
  have h := sum_overlap_le M N hin hout hY
  set W := (∑ t ∈ range (T + 1), |wt x T t|) ^ 2
  have hW : 0 ≤ W := sq_nonneg _
  rcases Nat.eq_zero_or_pos (Fintype.card U) with hn | hn
  · rw [hn]; simp
  · have hn' : (0 : ℝ) < Fintype.card U := by exact_mod_cast hn
    calc (1 / (Fintype.card U : ℝ)) ^ 2 * W * ∑ i, ∑ i', overlap N i i' * M.absSum i * M.absSum i'
        ≤ (1 / (Fintype.card U : ℝ)) ^ 2 * W * ((Fintype.card U : ℝ) * (dIn * dOut) * Y ^ 2) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = W * Y ^ 2 * (dIn * dOut) / (Fintype.card U : ℝ) := by
          field_simp

/-- **Theorem `thm:ga_bern_var`, variance (noiseless part).** Under [the staggered Bernoulli
design](hyp:P) with [probabilities whose consecutive gaps are at least `Δ > 0`](hyp:hΔ,hgap),
[coefficients supported on in-neighbourhoods `N`](hyp:hN) of [in-degree at most
`d_in`](hyp:hin) and [out-degree at most `d_out`](hyp:hout), and [coefficient masses at most
`Y_max`](hyp:hY), [`Var[TTÊ_PI(p)] ≤ 4 (T + 1)² d_in d_out Y_max² / (n Δ^{2T})`](goal). -/
theorem var_bernoulli_le {T : ℕ} (P : Schedule T) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ t < T, P.p t + Δ ≤ P.p (t + 1)) (M : Model U) {N : U → Finset U}
    (hN : M.Supported N) {dIn dOut : ℕ} (hin : ∀ i, (N i).card ≤ dIn)
    (hout : ∀ j, (univ.filter fun i => j ∈ N i).card ≤ dOut) {Y : ℝ}
    (hY : ∀ i, M.absSum i ≤ Y) :
    (P.design U).Var (fun s => est M P.p T (fun t => treat t s))
      ≤ 4 * (T + 1) ^ 2 * (dIn * dOut) * Y ^ 2 / ((Fintype.card U : ℝ) * Δ ^ (2 * T)) := by
  refine (var_est_le_deg (P.design U) (fun t s => treat t s) M P.p T hN
    (fun t ht t' ht' S S' h => P.cov_mono_disjoint h ht ht') hin hout hY).trans ?_
  have hW := sum_abs_wt_le hΔ hgap (fun t _ => P.p_nonneg t) (fun t ht => P.p_le_one ht)
  have hW0 : 0 ≤ ∑ t ∈ range (T + 1), |wt P.p T t| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsq : (∑ t ∈ range (T + 1), |wt P.p T t|) ^ 2 ≤ (2 * (T + 1) / Δ ^ T) ^ 2 :=
    pow_le_pow_left₀ hW0 hW 2
  have hrest : 0 ≤ Y ^ 2 * (dIn * dOut) / (Fintype.card U : ℝ) := by positivity
  calc (∑ t ∈ range (T + 1), |wt P.p T t|) ^ 2 * Y ^ 2 * (dIn * dOut) / (Fintype.card U : ℝ)
      = (∑ t ∈ range (T + 1), |wt P.p T t|) ^ 2
      * (Y ^ 2 * (dIn * dOut) / (Fintype.card U : ℝ)) := by
        ring
    _ ≤ (2 * (T + 1) / Δ ^ T) ^ 2 * (Y ^ 2 * (dIn * dOut) / (Fintype.card U : ℝ)) :=
        mul_le_mul_of_nonneg_right hsq hrest
    _ = 4 * (T + 1) ^ 2 * (dIn * dOut) * Y ^ 2 / ((Fintype.card U : ℝ) * Δ ^ (2 * T)) := by
        rcases Nat.eq_zero_or_pos (Fintype.card U) with hn | hn
        · rw [hn]; simp
        · have hn' : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
          have hΔ' : Δ ^ T ≠ 0 := pow_ne_zero _ hΔ.ne'
          rw [pow_mul', div_pow]
          field_simp
          ring

end CortezEichhornYu
