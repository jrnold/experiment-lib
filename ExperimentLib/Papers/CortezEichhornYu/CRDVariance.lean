/-
Cortez, Eichhorn & Yu (arXiv:2205.14552v4), §3 and Appendix A: the variance half of Theorem
`thm:ga_cr_var` (staggered completely randomized design), with explicit constants.

**Cross-stage moments.** For stages `t ≤ t' ≤ T` and disjoint sets `S, S'` with `|S| = a` and
`|S'| = b`, nested two-set exchangeability (`E_mono_pair_nested`) gives

  `C(n, a) C(n − a, b) · E[∏_S z^t ∏_{S'} z^{t'}] = C(k_t, a) C(k_{t'} − a, b)`

(`Counts.choose_mul_E_mono_pair`). So `E = [k_t/n]^a [(k_{t'} − a)/(n − a)]^b`, the paper's
display. The order `t ≤ t'` matters: units of `S` treated at `t` are among the `k_{t'}` treated at
`t'`. The display is not symmetric in `t` and `t'`.

* `Counts.cov_mono_pair`: `Cov = [k_t/n]^a ([(k_{t'} − a)/(n − a)]^b − [k_{t'}/n]^b)`.
* `Counts.abs_cov_mono_pair_le`: `|Cov| ≤ ab/n` for `t ≤ t'` (scaled `crazy_bound`).
  `Counts.abs_cov_mono_disjoint_le`: `|Cov| ≤ β²/n` for any `t, t' ≤ T` when `|S|, |S'| ≤ β`, with
  no condition linking `β` and `n`. The paper's `B₂ = O(β²/k₁)` discards the factor
  `[k_{t'}/n]^b ≤ 1`, which turns `1/k_{t'}` into `1/n`.
* `var_est_le_cov` (Lemma `eq:gen_var_bound` for the interpolation weights, with `B₁ = 1` and
  general `B₂`; the general lemma is in `GeneralVariance.lean`):
  `Var ≤ (1/n²)(Σ_t |w_t|)² Σ_{i,i'} ([N_i ∩ N_{i'} ≠ ∅] + B₂) A_i A_{i'}`;
  `var_est_le_cov_deg`: `Var ≤ (Σ_t |w_t|)² Y² (d_in d_out/n + B₂)`.
* `var_crd_le` (**Theorem `thm:ga_cr_var`, variance, noiseless**): with count gaps at least
  `Δ > 0`, `Var ≤ 4(T + 1)² Y² (d_in d_out/n + β²/n) (n/Δ)^{2T}`.
* `unbiased_crd_obs`, `var_crd_obs_le`: with noise; the variance gains
  `4(T + 1) σ² (n/Δ)^{2T}/n`.
* `var_crd_obs_le_paper` (**the paper's form**): when `T ≥ 1` and `k₁ > 0`,
  `Var ≤ 4(T + 1)² Y² (d_in d_out/n + β²/k₁)(n/Δ)^{2T} + 4(T + 1) σ² (n/Δ)^{2T}/n`, the paper's
  `O(β² Y² (d²/n + β²/k₁)(n/Δ_k)^{2β} + σ² β (n/Δ_k)^{2β}/n)` with `T = β`.
-/
module

public import ExperimentLib.Papers.CortezEichhornYu.ExchangePair
public import ExperimentLib.Papers.CortezEichhornYu.CrazyBound
public import ExperimentLib.Papers.CortezEichhornYu.Noise

@[expose] public section

open scoped BigOperators
open Finset MeasureTheory ProbabilityTheory
open Causalean.Experimentation.DesignBased

set_option linter.unusedSectionVars false

namespace CortezEichhornYu

variable {U : Type*} [Fintype U] [DecidableEq U]

lemma card_add_card_le_of_disjoint {S S' : Finset U} (h : Disjoint S S') :
    S.card + S'.card ≤ Fintype.card U := by
  rw [← Finset.card_union_of_disjoint h]
  exact Finset.card_le_univ _

namespace Counts

variable {T : ℕ} (κ : Counts T) (hκ : κ.k T ≤ Fintype.card U)

/-- **Cross-stage moments of the staggered CRD.** For [disjoint sets](hyp:hSS') and [stages `t ≤
t' ≤ T`](hyp:htt',ht'), [`C(n, |S|) C(n − |S|, |S'|) · E[∏_S z^t ∏_{S'} z^{t'}] = C(k_t, |S|)
C(k_{t'} − |S|, |S'|)`](goal). -/
theorem choose_mul_E_mono_pair {S S' : Finset U} (hSS' : Disjoint S S') {t t' : ℕ}
    (htt' : t ≤ t') (ht' : t' ≤ T) :
    ((Fintype.card U).choose S.card : ℝ) * ((Fintype.card U - S.card).choose S'.card : ℝ) *
        (κ.design U hκ).E (fun s => mono S (treat t s) * mono S' (treat t' s))
      = ((κ.k t).choose S.card : ℝ) * ((κ.k t' - S.card).choose S'.card : ℝ) := by
  have h := E_mono_pair_nested (κ.permInvariant hκ) (fun v : Fin (T + 2) => (v : ℕ) ≤ t)
    (fun v : Fin (T + 2) => (v : ℕ) ≤ t') (fun v hv => le_trans hv htt') hSS'
  change _ * (κ.design U hκ).E (fun s => mono S (fun j => decide ((s j : ℕ) ≤ t)) *
    mono S' (fun j => decide ((s j : ℕ) ≤ t'))) = _
  rw [h, E_congr_support (κ.design U hκ) (G := fun _ => ((κ.k t).choose S.card : ℝ) *
    ((κ.k t' - S.card).choose S'.card : ℝ)), FiniteDesign.E_const]
  intro s hs
  have hm := κ.mem_support_of_p hκ hs
  simp only [support, Finset.mem_filter, Finset.mem_univ, true_and] at hm
  have h1 : count (fun v : Fin (T + 2) => (v : ℕ) ≤ t) s = κ.k t := hm ⟨t, by omega⟩
  have h2 : count (fun v : Fin (T + 2) => (v : ℕ) ≤ t') s = κ.k t' := hm ⟨t', by omega⟩
  simp only [h1, h2]

/-- [`E[∏_S z^t] = [k_t/n]^{|S|}`](goal) in `q` form, for [a stage `t ≤ T`](hyp:ht). -/
theorem E_mono_q (S : Finset U) {t : ℕ} (ht : t ≤ T) :
    (κ.design U hκ).E (fun s => mono S (treat t s)) = q (κ.k t) (Fintype.card U) S.card := by
  have h := κ.choose_mul_E_mono hκ S ht
  have hc : ((Fintype.card U).choose S.card : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Finset.card_le_univ S)).ne'
  unfold q
  rw [eq_div_iff hc, mul_comm, h]

/-- [`E[∏_S z^t ∏_{S'} z^{t'}] = [k_t/n]^a [(k_{t'} − a)/(n − a)]^b`](goal) for [disjoint
sets](hyp:hSS') of sizes `a, b` and [stages `t ≤ t' ≤ T`](hyp:htt',ht'). -/
theorem E_mono_pair_q {S S' : Finset U} (hSS' : Disjoint S S') {t t' : ℕ} (htt' : t ≤ t')
    (ht' : t' ≤ T) :
    (κ.design U hκ).E (fun s => mono S (treat t s) * mono S' (treat t' s))
      = q (κ.k t) (Fintype.card U) S.card
        * q (κ.k t' - S.card) (Fintype.card U - S.card) S'.card := by
  have h := κ.choose_mul_E_mono_pair hκ hSS' htt' ht'
  have hab := card_add_card_le_of_disjoint hSS'
  have hc1 : ((Fintype.card U).choose S.card : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hc2 : ((Fintype.card U - S.card).choose S'.card : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  unfold q
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hc1 hc2), ← h]
  ring

/-- **Cross-stage covariance.** For [disjoint sets](hyp:hSS') of sizes `a, b` and [stages `t ≤
t' ≤ T`](hyp:htt',ht'), [`Cov(∏_S z^t, ∏_{S'} z^{t'}) = [k_t/n]^a ([(k_{t'} − a)/(n − a)]^b −
[k_{t'}/n]^b)`](goal). -/
theorem cov_mono_pair {S S' : Finset U} (hSS' : Disjoint S S') {t t' : ℕ} (htt' : t ≤ t')
    (ht' : t' ≤ T) :
    (κ.design U hκ).Cov (fun s => mono S (treat t s)) (fun s => mono S' (treat t' s))
      = q (κ.k t) (Fintype.card U) S.card
        * (q (κ.k t' - S.card) (Fintype.card U - S.card) S'.card
          - q (κ.k t') (Fintype.card U) S'.card) := by
  rw [FiniteDesign.Cov_eq, κ.E_mono_pair_q hκ hSS' htt' ht', κ.E_mono_q hκ S (htt'.trans ht'),
    κ.E_mono_q hκ S' ht']
  ring

/-- **Covariance bound for disjoint sets, ordered stages.** For [disjoint sets](hyp:hSS') of
sizes `a, b` and [stages `t ≤ t' ≤ T`](hyp:htt',ht'), [`|Cov(∏_S z^t, ∏_{S'} z^{t'})| ≤
ab/n`](goal). -/
theorem abs_cov_mono_pair_le {S S' : Finset U} (hSS' : Disjoint S S') {t t' : ℕ}
    (htt' : t ≤ t') (ht' : t' ≤ T) :
    |(κ.design U hκ).Cov (fun s => mono S (treat t s)) (fun s => mono S' (treat t' s))|
      ≤ (S.card * S'.card : ℝ) / (Fintype.card U : ℝ) := by
  have hab := card_add_card_le_of_disjoint hSS'
  have hR : 0 ≤ (S.card * S'.card : ℝ) / (Fintype.card U : ℝ) := by positivity
  rw [κ.cov_mono_pair hκ hSS' htt' ht']
  have hkT : κ.k t' ≤ Fintype.card U := (κ.k_mono ht').trans hκ
  by_cases hka : S.card ≤ κ.k t
  · have hka' : S.card ≤ κ.k t' := hka.trans (κ.k_mono htt')
    obtain ⟨h0, h1⟩ := scaled_crazy_bound (b := S'.card) hka' hkT hab
    have hq0 := q_nonneg (κ.k t) (Fintype.card U) S.card
    have hq1 := q_le_one ((κ.k_mono (htt'.trans ht')).trans hκ) (n := Fintype.card U) S.card
    rw [abs_mul, abs_of_nonneg hq0, abs_sub_comm, abs_of_nonneg h0]
    calc q (κ.k t) (Fintype.card U) S.card * (q (κ.k t') (Fintype.card U) S'.card
          - q (κ.k t' - S.card) (Fintype.card U - S.card) S'.card)
        ≤ 1 * (q (κ.k t') (Fintype.card U) S'.card
          - q (κ.k t' - S.card) (Fintype.card U - S.card) S'.card) :=
          mul_le_mul_of_nonneg_right hq1 h0
      _ ≤ _ := by rw [one_mul]; exact h1
  · rw [q_eq_zero (by omega), zero_mul, abs_zero]
    exact hR

/-- **Covariance bound for disjoint sets (the paper's `B₂`).** For [disjoint sets](hyp:hSS') of
[sizes at most `β`](hyp:hS,hS') and [any stages `t, t' ≤ T`](hyp:ht,ht'),
[`|Cov(∏_S z^t, ∏_{S'} z^{t'})| ≤ β²/n`](goal). -/
theorem abs_cov_mono_disjoint_le {β : ℕ} {S S' : Finset U}
    (hSS' : Disjoint S S') (hS : S.card ≤ β) (hS' : S'.card ≤ β) {t t' : ℕ} (ht : t ≤ T)
    (ht' : t' ≤ T) :
    |(κ.design U hκ).Cov (fun s => mono S (treat t s)) (fun s => mono S' (treat t' s))|
      ≤ (β ^ 2 : ℝ) / (Fintype.card U : ℝ) := by
  have key : ∀ a b : ℕ, a ≤ β → b ≤ β →
      (a * b : ℝ) / (Fintype.card U : ℝ) ≤ (β ^ 2 : ℝ) / (Fintype.card U : ℝ) := by
    intro a b ha hb
    have ha' : (a : ℝ) ≤ β := by exact_mod_cast ha
    have hb' : (b : ℝ) ≤ β := by exact_mod_cast hb
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [sq]
    exact mul_le_mul ha' hb' (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rcases le_total t t' with htt' | htt'
  · exact (κ.abs_cov_mono_pair_le hκ hSS' htt' ht').trans (key _ _ hS hS')
  · rw [FiniteDesign.Cov_comm]
    refine (κ.abs_cov_mono_pair_le hκ hSS'.symm htt' ht).trans ?_
    exact key _ _ hS' hS

end Counts

/-- `[N_i ∩ N_{i'} ≠ ∅] + B`. -/
def overlapB (N : U → Finset U) (B : ℝ) (i i' : U) : ℝ := overlap N i i' + B

/-- **Lemma `eq:gen_var_bound` for the interpolation weights, with `B₁ = 1`.** Under
[any design](hyp:D), if [the model's coefficients are supported on `N`](hyp:hN),
[it has degree at most `β`](hyp:hβ) and [monomials on disjoint sets of size at most
`β` have covariance at most `B ≥ 0`](hyp:hB,hcov) at all stages `t, t' ≤ T`, then
[`Var ≤ (1/n²)(Σ_t |w_t|)² Σ_{i,i'} ([N_i ∩ N_{i'} ≠ ∅] + B) A_i A_{i'}`](goal). -/
theorem var_est_le_cov {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (Z : ℕ → Ω → U → Bool)
    (M : Model U) (x : ℕ → ℝ) (T : ℕ) {N : U → Finset U} (hN : M.Supported N) {β : ℕ}
    (hβ : M.HasDegree β) {B : ℝ} (hB : 0 ≤ B)
    (hcov : ∀ t ≤ T, ∀ t' ≤ T, ∀ S S' : Finset U, Disjoint S S' → S.card ≤ β → S'.card ≤ β →
      |D.Cov (fun ω => mono S (Z t ω)) (fun ω => mono S' (Z t' ω))| ≤ B) :
    D.Var (fun ω => est M x T (fun t => Z t ω))
      ≤ (1 / (Fintype.card U : ℝ)) ^ 2 * (∑ t ∈ range (T + 1), |wt x T t|) ^ 2 *
          ∑ i, ∑ i', overlapB N B i i' * M.absSum i * M.absSum i' := by
  rw [var_est_eq]
  set a := coef M x T with ha
  set C : (U × ℕ × Finset U) → (U × ℕ × Finset U) → ℝ := fun k l =>
    D.Cov (fun ω => mono k.2.2 (Z k.2.1 ω)) (fun ω => mono l.2.2 (Z l.2.1 ω))
  have hO : ∀ i i', 0 ≤ overlapB N B i i' := by
    intro i i'; unfold overlapB overlap; split_ifs <;> linarith
  have hterm : ∀ k ∈ idx U T, ∀ l ∈ idx U T,
      a k * a l * C k l ≤ |a k| * |a l| * overlapB N B k.1 l.1 := by
    intro k hk l hl
    have htk : k.2.1 ≤ T := by
      simp [idx] at hk; omega
    have htl : l.2.1 ≤ T := by
      simp [idx] at hl; omega
    by_cases hck : M.c k.1 k.2.2 = 0
    · have : a k = 0 := by simp [a, coef, hck]
      rw [this, zero_mul, zero_mul, abs_zero, zero_mul, zero_mul]
    by_cases hcl : M.c l.1 l.2.2 = 0
    · have : a l = 0 := by simp [a, coef, hcl]
      rw [this, mul_zero, zero_mul, abs_zero, mul_zero, zero_mul]
    have hSk : k.2.2.card ≤ β := by
      by_contra h; push Not at h; exact hck (hβ _ _ h)
    have hSl : l.2.2.card ≤ β := by
      by_contra h; push Not at h; exact hcl (hβ _ _ h)
    have hCb : |C k l| ≤ overlapB N B k.1 l.1 := by
      by_cases hdis : Disjoint (N k.1) (N l.1)
      · have hS : Disjoint k.2.2 l.2.2 :=
          Finset.disjoint_of_subset_left (hN _ _ hck)
            (Finset.disjoint_of_subset_right (hN _ _ hcl) hdis)
        simp only [overlapB, overlap, hdis, ↓reduceIte, zero_add]
        exact hcov _ htk _ htl _ _ hS hSk hSl
      · simp only [overlapB, overlap, hdis, ↓reduceIte]
        have := abs_cov_mono_le D k.2.2 l.2.2 (Z k.2.1) (Z l.2.1)
        linarith
    calc a k * a l * C k l ≤ |a k * a l * C k l| := le_abs_self _
      _ = |a k| * |a l| * |C k l| := by rw [abs_mul, abs_mul]
      _ ≤ |a k| * |a l| * overlapB N B k.1 l.1 :=
          mul_le_mul_of_nonneg_left hCb (by positivity)
  refine (Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun l hl => hterm k hk l hl).trans
    (le_of_eq ?_)
  rw [idx, sum_sum_factor, ha]
  simp only [sum_abs_coef]
  set W := ∑ t ∈ range (T + 1), |wt x T t|
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  ring

/-- [`Var ≤ (Σ_t |w_t|)² Y² (d_in d_out/n + B)`](goal) under [the hypotheses of
`var_est_le_cov`](hyp:hN,hβ,hB,hcov) with [degree bounds](hyp:hin,hout) and [coefficient masses at
most `Y`](hyp:hY). -/
theorem var_est_le_cov_deg {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (Z : ℕ → Ω → U → Bool)
    (M : Model U) (x : ℕ → ℝ) (T : ℕ) {N : U → Finset U} (hN : M.Supported N) {β : ℕ}
    (hβ : M.HasDegree β) {B : ℝ} (hB : 0 ≤ B)
    (hcov : ∀ t ≤ T, ∀ t' ≤ T, ∀ S S' : Finset U, Disjoint S S' → S.card ≤ β → S'.card ≤ β →
      |D.Cov (fun ω => mono S (Z t ω)) (fun ω => mono S' (Z t' ω))| ≤ B)
    {dIn dOut : ℕ} (hin : ∀ i, (N i).card ≤ dIn)
    (hout : ∀ j, (univ.filter fun i => j ∈ N i).card ≤ dOut) {Y : ℝ}
    (hY : ∀ i, M.absSum i ≤ Y) :
    D.Var (fun ω => est M x T (fun t => Z t ω))
      ≤ (∑ t ∈ range (T + 1), |wt x T t|) ^ 2 * Y ^ 2 *
          ((dIn * dOut : ℝ) / (Fintype.card U : ℝ) + B) := by
  refine (var_est_le_cov D Z M x T hN hβ hB hcov).trans ?_
  have hA0 : ∀ i, 0 ≤ M.absSum i := fun i => Finset.sum_nonneg fun S _ => abs_nonneg _
  have h1 := sum_overlap_le M N hin hout hY
  have h2 : ∑ i, ∑ i', B * M.absSum i * M.absSum i'
      ≤ (Fintype.card U : ℝ) ^ 2 * B * Y ^ 2 := by
    calc ∑ i, ∑ i', B * M.absSum i * M.absSum i' ≤ ∑ _i : U, ∑ _i' : U, B * Y * Y := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => ?_
          have hYi : 0 ≤ Y := (hA0 i).trans (hY i)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hY i) hB) (hY i') (hA0 i')
            (mul_nonneg hB hYi)
      _ = (Fintype.card U : ℝ) ^ 2 * B * Y ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hsplit : ∑ i, ∑ i', overlapB N B i i' * M.absSum i * M.absSum i'
      = ∑ i, ∑ i', overlap N i i' * M.absSum i * M.absSum i'
        + ∑ i, ∑ i', B * M.absSum i * M.absSum i' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i' _ => ?_
    simp only [overlapB]; ring
  rw [hsplit]
  set W := (∑ t ∈ range (T + 1), |wt x T t|) ^ 2
  have hW : 0 ≤ W := sq_nonneg _
  rcases Nat.eq_zero_or_pos (Fintype.card U) with hn | hn
  · rw [hn]; simp only [Nat.cast_zero, div_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul, zero_add]
    positivity
  · have hn' : (0 : ℝ) < Fintype.card U := by exact_mod_cast hn
    calc (1 / (Fintype.card U : ℝ)) ^ 2 * W *
          (∑ i, ∑ i', overlap N i i' * M.absSum i * M.absSum i'
            + ∑ i, ∑ i', B * M.absSum i * M.absSum i')
        ≤ (1 / (Fintype.card U : ℝ)) ^ 2 * W *
          ((Fintype.card U : ℝ) * (dIn * dOut) * Y ^ 2 + (Fintype.card U : ℝ) ^ 2 * B * Y ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
      _ = W * Y ^ 2 * ((dIn * dOut : ℝ) / (Fintype.card U : ℝ) + B) := by
          field_simp

omit [DecidableEq U] in
/-- The CRD nodes `k_t/n` lie in `[0, 1]` and have gaps at least `Δ/n`. -/
lemma crd_nodes {T : ℕ} (κ : Counts T) (hκ : κ.k T ≤ Fintype.card U) [Nonempty U] {Δ : ℝ}
    (hgap : ∀ t < T, (κ.k t : ℝ) + Δ ≤ κ.k (t + 1)) :
    (∀ t < T, (κ.k t : ℝ) / Fintype.card U + Δ / Fintype.card U
        ≤ (κ.k (t + 1) : ℝ) / Fintype.card U) ∧
      (∀ t ≤ T, 0 ≤ (κ.k t : ℝ) / Fintype.card U) ∧
      (∀ t ≤ T, (κ.k t : ℝ) / Fintype.card U ≤ 1) := by
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  refine ⟨fun t ht => ?_, fun t _ => by positivity, fun t ht => ?_⟩
  · rw [← add_div]
    exact div_le_div_of_nonneg_right (hgap t ht) hn.le
  · rw [div_le_one hn]
    exact_mod_cast (κ.k_mono ht).trans hκ

/-- `2(T + 1)/(Δ/n)^T = 2(T + 1)(n/Δ)^T`. -/
lemma sq_sum_abs_wt_crd_le {T : ℕ} {W n Δ : ℝ} (hn : 0 < n) (hΔ : 0 < Δ) (hW0 : 0 ≤ W)
    (hW : W ≤ 2 * (T + 1) / (Δ / n) ^ T) :
    W ^ 2 ≤ 4 * (T + 1) ^ 2 * (n / Δ) ^ (2 * T) := by
  have e : 2 * ((T : ℝ) + 1) / (Δ / n) ^ T = 2 * (T + 1) * (n / Δ) ^ T := by
    rw [div_pow, div_pow]; field_simp
  rw [e] at hW
  calc W ^ 2 ≤ (2 * (T + 1) * (n / Δ) ^ T) ^ 2 := pow_le_pow_left₀ hW0 hW 2
    _ = 4 * (T + 1) ^ 2 * (n / Δ) ^ (2 * T) := by rw [pow_mul]; ring

/-- **Theorem `thm:ga_cr_var`, variance (noiseless part).** Under [the staggered CRD with counts
`k`](hyp:κ,hκ) whose [consecutive gaps are at least `Δ > 0`](hyp:hΔ,hgap), for [a model of degree
at most `β`](hyp:hβ) with [coefficients supported on in-neighbourhoods `N`](hyp:hN) of
[in-degree at most `d_in`](hyp:hin) and [out-degree at most `d_out`](hyp:hout), and [coefficient
masses at most `Y`](hyp:hY), [`Var[TTÊ_PI(k/n)] ≤ 4(T + 1)² Y² (d_in d_out/n + β²/n)
(n/Δ)^{2T}`](goal). -/
theorem var_crd_le [Nonempty U] {T : ℕ} (κ : Counts T) (hκ : κ.k T ≤ Fintype.card U) {Δ : ℝ}
    (hΔ : 0 < Δ) (hgap : ∀ t < T, (κ.k t : ℝ) + Δ ≤ κ.k (t + 1)) (M : Model U)
    {N : U → Finset U} (hN : M.Supported N) {dIn dOut : ℕ} (hin : ∀ i, (N i).card ≤ dIn)
    (hout : ∀ j, (univ.filter fun i => j ∈ N i).card ≤ dOut) {Y : ℝ}
    (hY : ∀ i, M.absSum i ≤ Y) {β : ℕ} (hβ : M.HasDegree β) :
    (κ.design U hκ).Var
        (fun s => est M (fun t => (κ.k t : ℝ) / Fintype.card U) T (fun t => treat t s))
      ≤ 4 * (T + 1) ^ 2 * Y ^ 2 *
          ((dIn * dOut : ℝ) / Fintype.card U + (β ^ 2 : ℝ) / Fintype.card U) *
          ((Fintype.card U : ℝ) / Δ) ^ (2 * T) := by
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  have hB : (0 : ℝ) ≤ (β ^ 2 : ℝ) / Fintype.card U := by positivity
  refine (var_est_le_cov_deg (κ.design U hκ) (fun t s => treat t s) M _ T hN hβ hB
    (fun t ht t' ht' S S' hSS' hS hS' => κ.abs_cov_mono_disjoint_le hκ hSS' hS hS' ht ht')
    hin hout hY).trans ?_
  obtain ⟨hgap', h0, h1⟩ := crd_nodes κ hκ hgap
  have hW := sum_abs_wt_le (div_pos hΔ hn) hgap' h0 h1
  have hW0 : 0 ≤ ∑ t ∈ range (T + 1), |wt (fun t => (κ.k t : ℝ) / Fintype.card U) T t| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsq := sq_sum_abs_wt_crd_le hn hΔ hW0 hW
  have hrest : 0 ≤ Y ^ 2 * ((dIn * dOut : ℝ) / Fintype.card U
      + (β ^ 2 : ℝ) / Fintype.card U) := by positivity
  have := mul_le_mul_of_nonneg_right hsq hrest
  linarith

omit [DecidableEq U] in
/-- [The fractions `k_t/n` are distinct](goal) when [the counts have gaps at least
`Δ > 0`](hyp:hΔ,hgap). -/
lemma Counts.distinct_of_gap [Nonempty U] {T : ℕ} (κ : Counts T) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ t < T, (κ.k t : ℝ) + Δ ≤ κ.k (t + 1)) :
    Distinct (fun t => (κ.k t : ℝ) / Fintype.card U) T := by
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  intro s hs t ht hst
  simp only [Finset.coe_range, Set.mem_Iio] at hs ht
  by_contra hne
  have h := abs_sub_ge (x := fun t => (κ.k t : ℝ)) hΔ.le hgap (Nat.lt_succ_iff.mp hs)
    (Nat.lt_succ_iff.mp ht) hne
  have he : (κ.k s : ℝ) = κ.k t := by
    have := hst
    simp only at this
    field_simp at this
    exact this
  simp only [he, sub_self, abs_zero] at h
  linarith

variable {E : Type*} [MeasurableSpace E]

/-- **Theorem `thm:ga_cr_var`, unbiasedness with noise.** Under [the staggered CRD with counts
`k`](hyp:κ,hκ), [distinct fractions `k_t/n`](hyp:hx), [a model of degree at most
`β ≤ T`](hyp:hβ,hβT) and [independent mean-zero noise](hyp:ν), [the estimator on the noisy
outcomes is unbiased for the TTE](goal). -/
theorem unbiased_crd_obs [Nonempty U] {T : ℕ} (ν : Noise (U × Fin (T + 1)) E) (κ : Counts T)
    (hκ : κ.k T ≤ Fintype.card U) (hx : Distinct (fun t => (κ.k t : ℝ) / Fintype.card U) T)
    (M : Model U) {β : ℕ} (hβ : M.HasDegree β) (hβT : β ≤ T) :
    ∫ p, estObs M (fun t => (κ.k t : ℝ) / Fintype.card U) T (fun t => treat t p.1)
        (fun k => ν.ε k p.2) ∂(joint (κ.design U hκ) ν) = M.tte := by
  rw [E_estObs (κ.design U hκ) (fun t s => treat t s) M _ T ν]
  exact unbiased_crd κ hκ hx M hβ hβT

/-- **Theorem `thm:ga_cr_var`, variance with noise.** Under the hypotheses of `var_crd_le` and
[independent noise of mean zero and variance `σ²`](hyp:ν), [`Var ≤ 4(T + 1)² Y² (d_in d_out/n +
β²/n) (n/Δ)^{2T} + 4(T + 1) σ² (n/Δ)^{2T}/n`](goal). -/
theorem var_crd_obs_le [Nonempty U] {T : ℕ} (ν : Noise (U × Fin (T + 1)) E) (κ : Counts T)
    (hκ : κ.k T ≤ Fintype.card U) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ t < T, (κ.k t : ℝ) + Δ ≤ κ.k (t + 1)) (M : Model U) {N : U → Finset U}
    (hN : M.Supported N) {dIn dOut : ℕ} (hin : ∀ i, (N i).card ≤ dIn)
    (hout : ∀ j, (univ.filter fun i => j ∈ N i).card ≤ dOut) {Y : ℝ}
    (hY : ∀ i, M.absSum i ≤ Y) {β : ℕ} (hβ : M.HasDegree β) :
    Var[fun p => estObs M (fun t => (κ.k t : ℝ) / Fintype.card U) T (fun t => treat t p.1)
        (fun k => ν.ε k p.2); joint (κ.design U hκ) ν]
      ≤ 4 * (T + 1) ^ 2 * Y ^ 2 *
          ((dIn * dOut : ℝ) / Fintype.card U + (β ^ 2 : ℝ) / Fintype.card U) *
          ((Fintype.card U : ℝ) / Δ) ^ (2 * T)
        + 4 * (T + 1) * ν.σ2 * ((Fintype.card U : ℝ) / Δ) ^ (2 * T) / Fintype.card U := by
  rw [var_estObs (κ.design U hκ) (fun t s => treat t s) M _ T ν]
  refine add_le_add (var_crd_le κ hκ hΔ hgap M hN hin hout hY hβ) ?_
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  obtain ⟨hgap', h0, h1⟩ := crd_nodes κ hκ hgap
  have h := sum_wt_sq_le (div_pos hΔ hn) hgap' h0 h1
  have e : 4 * ((T : ℝ) + 1) / (Δ / Fintype.card U) ^ (2 * T)
      = 4 * (T + 1) * ((Fintype.card U : ℝ) / Δ) ^ (2 * T) := by
    rw [div_pow, div_pow]; field_simp
  rw [e] at h
  calc ν.σ2 / (Fintype.card U : ℝ) *
        ∑ t ∈ range (T + 1), wt (fun t => (κ.k t : ℝ) / Fintype.card U) T t ^ 2
      ≤ ν.σ2 / (Fintype.card U : ℝ) * (4 * (T + 1) * ((Fintype.card U : ℝ) / Δ) ^ (2 * T)) :=
        mul_le_mul_of_nonneg_left h ν.σ2_div_card_nonneg
    _ = _ := by ring

/-- **Theorem `thm:ga_cr_var`, variance, in the paper's form.** Under the hypotheses of
`var_crd_obs_le`, with [at least two stages and `k₁ > 0`](hyp:hT,hk1), [`Var ≤ 4(T + 1)² Y²
(d_in d_out/n + β²/k₁)(n/Δ)^{2T} + 4(T + 1) σ² (n/Δ)^{2T}/n`](goal): the paper's
`O(β² Y² (d²/n + β²/k₁)(n/Δ_k)^{2β} + σ² β (n/Δ_k)^{2β}/n)` with `T = β`. -/
theorem var_crd_obs_le_paper [Nonempty U] {T : ℕ} (ν : Noise (U × Fin (T + 1)) E) (κ : Counts T)
    (hκ : κ.k T ≤ Fintype.card U) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ t < T, (κ.k t : ℝ) + Δ ≤ κ.k (t + 1)) (M : Model U) {N : U → Finset U}
    (hN : M.Supported N) {dIn dOut : ℕ} (hin : ∀ i, (N i).card ≤ dIn)
    (hout : ∀ j, (univ.filter fun i => j ∈ N i).card ≤ dOut) {Y : ℝ}
    (hY : ∀ i, M.absSum i ≤ Y) {β : ℕ} (hβ : M.HasDegree β) (hT : 1 ≤ T) (hk1 : 0 < κ.k 1) :
    Var[fun p => estObs M (fun t => (κ.k t : ℝ) / Fintype.card U) T (fun t => treat t p.1)
        (fun k => ν.ε k p.2); joint (κ.design U hκ) ν]
      ≤ 4 * (T + 1) ^ 2 * Y ^ 2 *
          ((dIn * dOut : ℝ) / Fintype.card U + (β ^ 2 : ℝ) / κ.k 1) *
          ((Fintype.card U : ℝ) / Δ) ^ (2 * T)
        + 4 * (T + 1) * ν.σ2 * ((Fintype.card U : ℝ) / Δ) ^ (2 * T) / Fintype.card U := by
  refine (var_crd_obs_le ν κ hκ hΔ hgap M hN hin hout hY hβ).trans (add_le_add ?_ le_rfl)
  have hk1' : (0 : ℝ) < κ.k 1 := by exact_mod_cast hk1
  have hk1n : (κ.k 1 : ℝ) ≤ Fintype.card U := by exact_mod_cast (κ.k_mono hT).trans hκ
  have hB : (β ^ 2 : ℝ) / Fintype.card U ≤ (β ^ 2 : ℝ) / κ.k 1 :=
    div_le_div_of_nonneg_left (by positivity) hk1' hk1n
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl hB)
    (by positivity)) (by positivity)

end CortezEichhornYu
