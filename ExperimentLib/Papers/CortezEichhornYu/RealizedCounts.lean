/-
Cortez, Eichhorn & Yu (arXiv:2205.14552v4), §3 and Appendix A: the bias half of Theorem
`thm:ga_varred`. Under BRD(`p`), the estimator `TTÊ_PI(k̂/n)` uses the realized treated counts
`k̂_t = #{j : v_j ≤ t}` as nodes. Following eq. `eq:bern_poly`, it is set to 0 when two consecutive
counts coincide (`estHat`).

* `reweightDesign` (`Statistics/DesignBased/Reweight`, formerly `condDesign` here): a design
  reweighted by a nonnegative statistic `h` with `E[h] > 0`; `E_reweightDesign`:
  `E'[F] = E[F h]/E[h]`.
* `E_est_mul_of_marginals`: if `E[∏_S z^t · h] = Q_{|S|}(x_t) E[h]` for every small `S`, then
  `E[TTÊ_PI(x) · h] = TTE · E[h]`. This is `unbiased_of_marginals` under `reweightDesign`.
* `Schedule.permInvariant`: BRD is permutation invariant. Conditioning BRD on the realized count
  vector `c` therefore gives the staggered CRD(`c`) moments, by `E_mono_mul_inv` with
  `h = [k̂ = c]`.
* `E_estHat` (**Theorem `thm:ga_varred`, bias, exact**): for a model of degree `β ≤ T` and any
  schedule, `E[TTÊ_PI(k̂/n)] = TTE · P(E₁)`, with `E₁ = {k̂_0 < k̂_1 < ⋯ < k̂_T}`. So the bias is
  `−TTE · P(E₁ᶜ)`.
* `prob_tie`: `P(k̂_{t+1} = k̂_t) = (1 − (p_{t+1} − p_t))^n`, since a tie means no unit enters at
  stage `t + 1`.
* `abs_bias_estHat_le` (**the bias decays exponentially**): with gaps `p_{t+1} − p_t ≥ Δ`,
  `|E[TTÊ_PI(k̂/n)] − TTE| ≤ |TTE| · T · (1 − Δ)^n ≤ |TTE| · T · e^{−Δn}`.
* `estHatObs`, `E_estHatObs`, `abs_bias_estHatObs_le_exp`: the estimator on noisy observations has
  the same mean, although its weights depend on the assignment, so the same bias bound holds.
-/
module

public import ExperimentLib.Statistics.DesignBased.Variance
public import ExperimentLib.Statistics.DesignBased.Reweight
public import ExperimentLib.Papers.CortezEichhornYu.CRD
public import ExperimentLib.Papers.CortezEichhornYu.Noise
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

open scoped BigOperators
open Finset Polynomial MeasureTheory
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased (reweightDesign E_reweightDesign)

set_option linter.unusedSectionVars false

namespace CortezEichhornYu

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- **Unbiasedness given an event.** Under the hypotheses of `unbiased_of_marginals`, but with
[the monomial means weighted by a nonnegative statistic `h`](hyp:h0,hmarg), [`E[TTÊ_PI(x) · h] =
TTE · E[h]`](goal). -/
theorem E_est_mul_of_marginals {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω)
    (Z : ℕ → Ω → U → Bool) (h : Ω → ℝ) (h0 : ∀ ω, 0 ≤ h ω) (M : Model U) {β T : ℕ}
    (hβ : M.HasDegree β) (hβT : β ≤ T) {x : ℕ → ℝ} (hx : Distinct x T) (Q : ℕ → ℝ[X])
    (hQdeg : ∀ m, (Q m).natDegree ≤ m)
    (hQ : ∀ S : Finset U, S.card ≤ β →
      (Q S.card).eval 1 - (Q S.card).eval 0 = if S = ∅ then 0 else 1)
    (hmarg : ∀ t ≤ T, ∀ S : Finset U, S.card ≤ β →
      D.E (fun ω => mono S (Z t ω) * h ω) = (Q S.card).eval (x t) * D.E h) :
    D.E (fun ω => est M x T (fun t => Z t ω) * h ω) = M.tte * D.E h := by
  rcases (D.E_nonneg h0).lt_or_eq with hpos | hzero
  · have hu := unbiased_of_marginals (reweightDesign D h h0 hpos) Z M hβ hβT hx Q hQdeg hQ
      (fun t ht S hS => by rw [E_reweightDesign, hmarg t ht S hS]; field_simp)
    rw [E_reweightDesign] at hu
    field_simp at hu
    linarith
  · -- `h = 0` wherever the design puts mass
    have hz : ∀ ω, D.p ω * h ω = 0 := by
      have hsum : ∑ ω, D.p ω * h ω = 0 := hzero.symm
      intro ω
      exact (Finset.sum_eq_zero_iff_of_nonneg fun ω _ => mul_nonneg (D.p_nonneg ω) (h0 ω)).mp
        hsum ω (Finset.mem_univ _)
    rw [← hzero, mul_zero]
    unfold FiniteDesign.E
    refine Finset.sum_eq_zero fun ω _ => ?_
    dsimp only
    rw [show D.p ω * (est M x T (fun t => Z t ω) * h ω)
      = D.p ω * h ω * est M x T (fun t => Z t ω) by ring, hz ω, zero_mul]

namespace Schedule

variable {T : ℕ} (P : Schedule T)

/-- [The staggered Bernoulli design is permutation invariant](goal). -/
theorem permInvariant : PermInvariant (P.design U) := by
  intro σ s
  show ∏ i, P.stageDesign.p ((s ∘ σ) i) = ∏ i, P.stageDesign.p (s i)
  exact Equiv.prod_comp σ (fun i => P.stageDesign.p (s i))

end Schedule

section Realized

variable {T : ℕ}

/-- The [realized counts are strictly increasing](goal) at [entry stages `s`](hyp:s): the event
`E₁ = {k̂_0 < ⋯ < k̂_T}`. -/
def Incr (T : ℕ) (k : ℕ → ℕ) : Prop := ∀ t < T, k t < k (t + 1)

instance (k : ℕ → ℕ) : Decidable (Incr T k) := by unfold Incr; infer_instance

/-- The [estimator `TTÊ_PI(k̂/n)` with realized counts](goal) of [the model](hyp:M) at [entry
stages `s`](hyp:s): zero if two consecutive counts coincide (eq. `eq:bern_poly`). -/
noncomputable def estHat (M : Model U) (T : ℕ) (s : U → Fin (T + 2)) : ℝ :=
  if Incr T (fun t => Counts.cnt t s) then
    est M (fun t => (Counts.cnt t s : ℝ) / Fintype.card U) T (fun t => treat t s)
  else 0

omit [DecidableEq U] in
/-- The estimator only reads the nodes `x_0, …, x_T`. -/
lemma est_congr_nodes (M : Model U) {x x' : ℕ → ℝ} {T : ℕ} (h : ∀ t ≤ T, x t = x' t)
    (z : ℕ → U → Bool) : est M x T z = est M x' T z := by
  unfold est wt lag
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : t ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  congr 1
  congr 1 <;>
  · refine Finset.prod_congr rfl fun s hs => ?_
    have hs' : s ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hs))
    rw [h t ht', h s hs']

/-- The count vector `c : Fin (T + 1) → Fin (n + 1)` read as a function on `ℕ`. -/
def cN (c : Fin (T + 1) → Fin (Fintype.card U + 1)) (t : ℕ) : ℕ :=
  if h : t ≤ T then (c ⟨t, by omega⟩ : ℕ) else 0

/-- The [indicator that the realized counts equal `c`](goal) at [entry stages `s`](hyp:s). -/
noncomputable def hit (c : Fin (T + 1) → Fin (Fintype.card U + 1)) (s : U → Fin (T + 2)) : ℝ :=
  if ∀ t ≤ T, Counts.cnt t s = cN c t then 1 else 0

omit [DecidableEq U] in
lemma hit_nonneg (c : Fin (T + 1) → Fin (Fintype.card U + 1)) (s : U → Fin (T + 2)) :
    0 ≤ hit c s := by unfold hit; split_ifs <;> norm_num

omit [DecidableEq U] in
lemma hit_comp_perm (c : Fin (T + 1) → Fin (Fintype.card U + 1)) (σ : Equiv.Perm U)
    (s : U → Fin (T + 2)) : hit c (s ∘ σ) = hit c s := by
  simp only [hit, Counts.cnt_comp_perm]

omit [DecidableEq U] in
lemma cnt_le_card (t : ℕ) (s : U → Fin (T + 2)) : Counts.cnt t s ≤ Fintype.card U :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- The realized count vector of `s`. -/
def cStar (s : U → Fin (T + 2)) : Fin (T + 1) → Fin (Fintype.card U + 1) :=
  fun t => ⟨Counts.cnt t s, Nat.lt_succ_of_le (cnt_le_card _ s)⟩

omit [DecidableEq U] in
lemma cN_cStar (s : U → Fin (T + 2)) {t : ℕ} (ht : t ≤ T) :
    cN (cStar (U := U) s) t = Counts.cnt t s := by
  simp [cN, cStar, ht]

omit [DecidableEq U] in
lemma hit_cStar (s : U → Fin (T + 2)) : hit (cStar s) s = 1 := by
  unfold hit
  rw [ite_eq_left fun t ht => (cN_cStar s ht).symm]

omit [DecidableEq U] in
lemma hit_eq_zero {c : Fin (T + 1) → Fin (Fintype.card U + 1)} {s : U → Fin (T + 2)}
    (hc : c ≠ cStar s) : hit c s = 0 := by
  unfold hit
  rw [ite_eq_right]
  intro h
  apply hc
  funext t
  apply Fin.ext
  have := h t (Nat.lt_succ_iff.mp t.isLt)
  simp only [cN, Nat.lt_succ_iff.mp t.isLt, ↓reduceDIte, Fin.eta] at this
  simp only [cStar]
  exact this.symm

omit [DecidableEq U] in
/-- Sum over count vectors of a function times the hit indicator picks the realized vector. -/
lemma sum_hit (F : (Fin (T + 1) → Fin (Fintype.card U + 1)) → ℝ) (s : U → Fin (T + 2)) :
    ∑ c, F c * hit c s = F (cStar s) := by
  rw [Finset.sum_eq_single (cStar s) (fun c _ hc => by rw [hit_eq_zero hc, mul_zero])
    (fun h => (h (Finset.mem_univ _)).elim), hit_cStar, mul_one]

/-- A strictly increasing sequence on `0, …, T`, read through `ℕ → ℝ` by dividing by `n > 0`,
gives distinct nodes. -/
lemma distinct_of_incr {k : ℕ → ℕ} (hk : Incr T k) {n : ℝ} (hn : 0 < n) :
    Distinct (fun t => (k t : ℝ) / n) T := by
  have hlt : ∀ a b, a < b → b ≤ T → k a < k b := by
    intro a b hab hb
    induction b with
    | zero => omega
    | succ b ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hab with h | h
      · exact (ih h (by omega)).trans (hk b (by omega))
      · subst h; exact hk a (by omega)
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  have : (k a : ℝ) = k b := by
    have := hab; simp only at this
    field_simp at this; exact this
  have hk' : k a = k b := by exact_mod_cast this
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact absurd hk' (hlt a b h (by omega)).ne
  · exact absurd hk' (hlt b a h (by omega)).ne'

omit [DecidableEq U] in
/-- `estHat` as a sum over count vectors. -/
lemma estHat_eq_sum (M : Model U) (s : U → Fin (T + 2)) :
    estHat M T s = ∑ c : Fin (T + 1) → Fin (Fintype.card U + 1),
      (if Incr T (cN c) then
        est M (fun t => (cN c t : ℝ) / Fintype.card U) T (fun t => treat t s) else 0)
        * hit c s := by
  rw [sum_hit (fun c => if Incr T (cN c) then
    est M (fun t => (cN c t : ℝ) / Fintype.card U) T (fun t => treat t s) else 0) s]
  have hI : Incr T (cN (cStar (U := U) s)) ↔ Incr T (fun t => Counts.cnt t s) := by
    unfold Incr
    refine forall_congr' fun t => imp_congr_right fun ht => ?_
    rw [cN_cStar s ht.le, cN_cStar s (by omega)]
  unfold estHat
  by_cases h : Incr T (fun t => Counts.cnt t s)
  · rw [ite_eq_left h, ite_eq_left (hI.mpr h)]
    exact est_congr_nodes M (fun t ht => by rw [cN_cStar s ht]) _
  · rw [ite_eq_right h, ite_eq_right (mt hI.mp h)]

omit [DecidableEq U] in
/-- The indicator of `E₁` as a sum over count vectors. -/
lemma incr_ind_eq_sum (s : U → Fin (T + 2)) :
    (if Incr T (fun t => Counts.cnt t s) then (1 : ℝ) else 0)
      = ∑ c : Fin (T + 1) → Fin (Fintype.card U + 1),
          (if Incr T (cN c) then (1 : ℝ) else 0) * hit c s := by
  rw [sum_hit (fun c => if Incr T (cN c) then (1 : ℝ) else 0) s]
  have hI : Incr T (cN (cStar (U := U) s)) ↔ Incr T (fun t => Counts.cnt t s) := by
    unfold Incr
    refine forall_congr' fun t => imp_congr_right fun ht => ?_
    rw [cN_cStar s ht.le, cN_cStar s (by omega)]
  by_cases h : Incr T (fun t => Counts.cnt t s)
  · rw [ite_eq_left h, ite_eq_left (hI.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (mt hI.mp h)]

/-- **Theorem `thm:ga_varred`, bias, exact.** Under [BRD with any schedule](hyp:P) and for [a
model of degree at most `β`](hyp:hβ) with [`β ≤ T`](hyp:hβT), [`E[TTÊ_PI(k̂/n)] = TTE ·
P(k̂_0 < ⋯ < k̂_T)`](goal). -/
theorem E_estHat [Nonempty U] (P : Schedule T) (M : Model U) {β : ℕ} (hβ : M.HasDegree β)
    (hβT : β ≤ T) :
    (P.design U).E (estHat M T)
      = M.tte * (P.design U).E
          (fun s => if Incr T (fun t => Counts.cnt t s) then (1 : ℝ) else 0) := by
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  have hD := P.permInvariant (U := U)
  rw [(P.design U).E_congr (estHat_eq_sum M), FiniteDesign.E_sum,
    (P.design U).E_congr incr_ind_eq_sum, FiniteDesign.E_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : Incr T (cN c)
  · simp only [hc, ↓reduceIte, one_mul]
    refine E_est_mul_of_marginals (P.design U) (fun t s => treat t s) (hit c) (hit_nonneg c) M
      hβ hβT (distinct_of_incr hc hn) (fun m => crdPoly (Fintype.card U) m)
      (fun m => crdPoly_natDegree _ m)
      (fun S _ => by rw [crdPoly_one_sub_zero (Finset.card_le_univ S)]; simp [Finset.card_eq_zero])
      (fun t ht S _ => ?_)
    -- conditional marginal: `C(n, |S|) E[∏_S z^t · [k̂ = c]] = C(c_t, |S|) E[[k̂ = c]]`
    have h := E_mono_mul_inv hD (fun v : Fin (T + 2) => (v : ℕ) ≤ t) (hit c)
      (fun σ s => hit_comp_perm c σ s) S
    have hS : S.card ≤ Fintype.card U := Finset.card_le_univ S
    have hcn : ((Fintype.card U).choose S.card : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hS).ne'
    have hR : (P.design U).E (fun s => ((Counts.cnt t s).choose S.card : ℝ) * hit c s)
        = ((cN c t).choose S.card : ℝ) * (P.design U).E (hit c) := by
      rw [← FiniteDesign.E_const_mul]
      refine (P.design U).E_congr fun s => ?_
      unfold hit
      split_ifs with hh
      · rw [hh t ht]
      · simp
    change ((Fintype.card U).choose S.card : ℝ) * (P.design U).E (fun s =>
      mono S (fun j => decide ((s j : ℕ) ≤ t)) * hit c s) = _ at h
    change (P.design U).E (fun s => mono S (fun j => decide ((s j : ℕ) ≤ t)) * hit c s) = _
    rw [crdPoly_eval_frac Fintype.card_ne_zero, ← choose_div_choose]
    have h' : ((Fintype.card U).choose S.card : ℝ) * (P.design U).E (fun s =>
        mono S (fun j => decide ((s j : ℕ) ≤ t)) * hit c s)
        = ((cN c t).choose S.card : ℝ) * (P.design U).E (hit c) := by
      rw [h]; exact hR
    field_simp
    linarith [h']
  · simp only [hc, ↓reduceIte, zero_mul, FiniteDesign.E_const, mul_zero]

/-- **Bias of `TTÊ_PI(k̂/n)`.** [`E[TTÊ_PI(k̂/n)] − TTE = −TTE · P(E₁ᶜ)`](goal) under [the
hypotheses of `E_estHat`](hyp:P,hβ,hβT). -/
theorem bias_estHat [Nonempty U] (P : Schedule T) (M : Model U) {β : ℕ} (hβ : M.HasDegree β)
    (hβT : β ≤ T) :
    (P.design U).E (estHat M T) - M.tte
      = -(M.tte * (P.design U).E
          (fun s => if Incr T (fun t => Counts.cnt t s) then (0 : ℝ) else 1)) := by
  rw [E_estHat P M hβ hβT]
  have : (P.design U).E (fun s => if Incr T (fun t => Counts.cnt t s) then (0 : ℝ) else 1)
      = 1 - (P.design U).E (fun s => if Incr T (fun t => Counts.cnt t s) then (1 : ℝ) else 0) := by
    rw [(P.design U).E_congr (Y := fun s => 1 - (if Incr T (fun t => Counts.cnt t s) then
      (1 : ℝ) else 0)) (fun s => by split_ifs <;> ring), FiniteDesign.E_sub, FiniteDesign.E_const]
  rw [this]
  ring

namespace Schedule

variable (P : Schedule T)

lemma mass_succ {t : ℕ} (ht : t < T) : P.mass (t + 1) = P.p (t + 1) - P.p t := by
  unfold mass cdf
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]

/-- [`P(v ≠ t + 1) = 1 − (p_{t+1} − p_t)`](goal) for one unit and [`t < T`](hyp:ht). -/
lemma E_ne_succ {t : ℕ} (ht : t < T) :
    P.stageDesign.E (fun v => if (v : ℕ) = t + 1 then 0 else 1) = 1 - (P.p (t + 1) - P.p t) := by
  have h1 : P.stageDesign.E (fun v => if (v : ℕ) = t + 1 then 0 else 1)
      = 1 - P.stageDesign.E (fun v => if (v : ℕ) = t + 1 then 1 else 0) := by
    rw [P.stageDesign.E_congr (Y := fun v => 1 - (if (v : ℕ) = t + 1 then (1 : ℝ) else 0))
      (fun v => by split_ifs <;> ring), FiniteDesign.E_sub, FiniteDesign.E_const]
  rw [h1, ← P.mass_succ ht]
  congr 1
  unfold FiniteDesign.E stageDesign
  simp only [mul_ite, mul_one, mul_zero]
  have : ∀ v : Fin (T + 2), ((v : ℕ) = t + 1) ↔ v = ⟨t + 1, by omega⟩ := by
    intro v; constructor
    · intro h; exact Fin.ext h
    · intro h; rw [h]
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **A tie between stages `t` and `t + 1`.** [`P(k̂_{t+1} ≤ k̂_t) = (1 − (p_{t+1} − p_t))^n`](goal)
for [`t < T`](hyp:ht): a tie means no unit enters at stage `t + 1`. -/
theorem prob_tie {t : ℕ} (ht : t < T) :
    (P.design U).E (fun s => if Counts.cnt (t + 1) s ≤ Counts.cnt t s then (1 : ℝ) else 0)
      = (1 - (P.p (t + 1) - P.p t)) ^ Fintype.card U := by
  have hpt : ∀ s : U → Fin (T + 2),
      (if Counts.cnt (t + 1) s ≤ Counts.cnt t s then (1 : ℝ) else 0)
        = ∏ j, (if ((s j : Fin (T + 2)) : ℕ) = t + 1 then (0 : ℝ) else 1) := by
    intro s
    have hsub : (univ.filter fun j => ((s j : Fin (T + 2)) : ℕ) ≤ t)
        ⊆ univ.filter fun j => ((s j : Fin (T + 2)) : ℕ) ≤ t + 1 := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      omega
    by_cases hall : ∀ j, ((s j : Fin (T + 2)) : ℕ) ≠ t + 1
    · have heq : (univ.filter fun j => ((s j : Fin (T + 2)) : ℕ) ≤ t)
          = univ.filter fun j => ((s j : Fin (T + 2)) : ℕ) ≤ t + 1 := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := hall j
        omega
      have hle : Counts.cnt (t + 1) s ≤ Counts.cnt t s := by
        unfold Counts.cnt count; rw [heq]
      rw [ite_eq_left hle, Finset.prod_eq_one fun j _ => by rw [ite_eq_right (hall j)]]
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      have hlt : Counts.cnt t s < Counts.cnt (t + 1) s := by
        unfold Counts.cnt count
        refine Finset.card_lt_card ⟨hsub, fun h => ?_⟩
        have := h (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        omega
      rw [ite_eq_right (by omega), Finset.prod_eq_zero (Finset.mem_univ j) (by rw [ite_eq_left hj])]
  rw [(P.design U).E_congr hpt]
  unfold design
  rw [FiniteDesign.E_prod_prod (fun _ : U => P.stageDesign)
    (fun _ v => if (v : ℕ) = t + 1 then (0 : ℝ) else 1)]
  simp only [P.E_ne_succ ht, Finset.prod_const, Finset.card_univ]

end Schedule

/-- **Theorem `thm:ga_varred`, the bias decays exponentially.** Under [BRD whose consecutive
gaps are at least `Δ`](hyp:hgap), for [a model of degree at most `β ≤ T`](hyp:hβ,hβT),
[`|E[TTÊ_PI(k̂/n)] − TTE| ≤ |TTE| · T · (1 − Δ)^n`](goal). -/
theorem abs_bias_estHat_le [Nonempty U] (P : Schedule T) {Δ : ℝ}
    (hgap : ∀ t < T, P.p t + Δ ≤ P.p (t + 1)) (M : Model U) {β : ℕ} (hβ : M.HasDegree β)
    (hβT : β ≤ T) :
    |(P.design U).E (estHat M T) - M.tte| ≤ |M.tte| * T * (1 - Δ) ^ Fintype.card U := by
  rw [bias_estHat P M hβ hβT, abs_neg, abs_mul]
  -- `[E₁ᶜ] ≤ Σ_{t<T} [k̂_{t+1} ≤ k̂_t]`
  have hpt : ∀ s : U → Fin (T + 2),
      (if Incr T (fun t => Counts.cnt t s) then (0 : ℝ) else 1)
        ≤ ∑ t ∈ range T, (if Counts.cnt (t + 1) s ≤ Counts.cnt t s then (1 : ℝ) else 0) := by
    intro s
    by_cases h : Incr T (fun t => Counts.cnt t s)
    · rw [ite_eq_left h]
      exact Finset.sum_nonneg fun t _ => by split_ifs <;> norm_num
    · rw [ite_eq_right h]
      unfold Incr at h
      push Not at h
      obtain ⟨t, ht, hle⟩ := h
      calc (1 : ℝ) = if Counts.cnt (t + 1) s ≤ Counts.cnt t s then 1 else 0 := by
            rw [ite_eq_left hle]
        _ ≤ _ := Finset.single_le_sum (f := fun t => if Counts.cnt (t + 1) s ≤ Counts.cnt t s
              then (1 : ℝ) else 0) (fun t _ => by split_ifs <;> norm_num)
              (Finset.mem_range.mpr ht)
  have hE0 : 0 ≤ (P.design U).E
      (fun s => if Incr T (fun t => Counts.cnt t s) then (0 : ℝ) else 1) :=
    (P.design U).E_nonneg fun s => by split_ifs <;> norm_num
  have hE : (P.design U).E (fun s => if Incr T (fun t => Counts.cnt t s) then (0 : ℝ) else 1)
      ≤ T * (1 - Δ) ^ Fintype.card U := by
    calc _ ≤ (P.design U).E (fun s => ∑ t ∈ range T,
            (if Counts.cnt (t + 1) s ≤ Counts.cnt t s then (1 : ℝ) else 0)) :=
          FiniteDesign.E_mono _ hpt
      _ = ∑ t ∈ range T, (1 - (P.p (t + 1) - P.p t)) ^ Fintype.card U := by
          rw [FiniteDesign.E_sum]
          exact Finset.sum_congr rfl fun t ht => P.prob_tie (Finset.mem_range.mp ht)
      _ ≤ ∑ _t ∈ range T, (1 - Δ) ^ Fintype.card U := by
          refine Finset.sum_le_sum fun t ht => ?_
          have ht' := Finset.mem_range.mp ht
          have h1 := hgap t ht'
          have h0 : 0 ≤ 1 - (P.p (t + 1) - P.p t) := by
            linarith [P.p_le_one (show t + 1 ≤ T by omega), P.p_nonneg t]
          exact pow_le_pow_left₀ h0 (by linarith) _
      _ = T * (1 - Δ) ^ Fintype.card U := by
          rw [Finset.sum_const, card_range, nsmul_eq_mul]
  rw [abs_of_nonneg hE0]
  calc |M.tte| * (P.design U).E
        (fun s => if Incr T (fun t => Counts.cnt t s) then (0 : ℝ) else 1)
      ≤ |M.tte| * (T * (1 - Δ) ^ Fintype.card U) := mul_le_mul_of_nonneg_left hE (abs_nonneg _)
    _ = _ := by ring

/-- [`(1 − Δ)^n ≤ e^{−Δn}`](goal) for [`0 ≤ Δ ≤ 1`](hyp:h0,h1). -/
lemma one_sub_pow_le_exp {Δ : ℝ} (h1 : Δ ≤ 1) (n : ℕ) :
    (1 - Δ) ^ n ≤ Real.exp (-(Δ * n)) := by
  have h : 1 - Δ ≤ Real.exp (-Δ) := by linarith [Real.add_one_le_exp (-Δ)]
  calc (1 - Δ) ^ n ≤ Real.exp (-Δ) ^ n := pow_le_pow_left₀ (by linarith) h n
    _ = Real.exp (-(Δ * n)) := by rw [← Real.exp_natCast_mul]; ring_nf

/-- **Theorem `thm:ga_varred`, bias, exponential form.** Under the hypotheses of
`abs_bias_estHat_le` with [`Δ ≤ 1`](hyp:hΔ1), [`|E[TTÊ_PI(k̂/n)] − TTE| ≤ |TTE| · T ·
e^{−Δn}`](goal). -/
theorem abs_bias_estHat_le_exp [Nonempty U] (P : Schedule T) {Δ : ℝ} (hΔ1 : Δ ≤ 1)
    (hgap : ∀ t < T, P.p t + Δ ≤ P.p (t + 1)) (M : Model U) {β : ℕ} (hβ : M.HasDegree β)
    (hβT : β ≤ T) :
    |(P.design U).E (estHat M T) - M.tte|
      ≤ |M.tte| * T * Real.exp (-(Δ * Fintype.card U)) := by
  refine (abs_bias_estHat_le P hgap M hβ hβT).trans ?_
  exact mul_le_mul_of_nonneg_left (one_sub_pow_le_exp hΔ1 _) (by positivity)

/-- The [estimator `TTÊ_PI(k̂/n)` on noisy observations](goal) of [the model](hyp:M) at [entry
stages `s`](hyp:s) with [noise values](hyp:ε): zero if two consecutive counts coincide
(eq. `eq:bern_poly`). -/
noncomputable def estHatObs (M : Model U) (T : ℕ) (s : U → Fin (T + 2))
    (ε : U × Fin (T + 1) → ℝ) : ℝ :=
  if Incr T (fun t => Counts.cnt t s) then
    estObs M (fun t => (Counts.cnt t s : ℝ) / Fintype.card U) T (fun t => treat t s) ε
  else 0

/-- [The noise does not move the mean of `TTÊ_PI(k̂/n)`](goal), for [any schedule](hyp:P) and
[independent mean-zero noise](hyp:ν): given the assignment the weights are fixed. -/
theorem E_estHatObs {E : Type*} [MeasurableSpace E] (P : Schedule T) (M : Model U)
    (ν : Noise (U × Fin (T + 1)) E) :
    ∫ p, estHatObs M T p.1 (fun k => ν.ε k p.2) ∂(joint (P.design U) ν)
      = (P.design U).E (estHat M T) := by
  rw [← integral_joint (P.design U) ν (estHat M T) (fun s k =>
    if Incr T (fun t => Counts.cnt t s) then
      wt (fun t => (Counts.cnt t s : ℝ) / Fintype.card U) T k.2 / (Fintype.card U : ℝ) else 0)]
  congr 1
  funext p
  unfold estHatObs estHat
  by_cases h : Incr T (fun t => Counts.cnt t p.1)
  · simp only [h, ↓reduceIte, estObs_eq]
  · simp only [h, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]

/-- **Theorem `thm:ga_varred`, bias, with noise.** Under [BRD whose consecutive gaps are at least
`Δ`](hyp:hgap), [`Δ ≤ 1`](hyp:hΔ1), for [a model of degree at most `β ≤ T`](hyp:hβ,hβT) and
[independent mean-zero noise](hyp:ν), [the bias of `TTÊ_PI(k̂/n)` is at most
`|TTE| · T · e^{−Δn}`](goal). -/
theorem abs_bias_estHatObs_le_exp [Nonempty U] {E : Type*} [MeasurableSpace E] (P : Schedule T)
    (ν : Noise (U × Fin (T + 1)) E) {Δ : ℝ} (hΔ1 : Δ ≤ 1)
    (hgap : ∀ t < T, P.p t + Δ ≤ P.p (t + 1)) (M : Model U) {β : ℕ} (hβ : M.HasDegree β)
    (hβT : β ≤ T) :
    |∫ p, estHatObs M T p.1 (fun k => ν.ε k p.2) ∂(joint (P.design U) ν) - M.tte|
      ≤ |M.tte| * T * Real.exp (-(Δ * Fintype.card U)) := by
  rw [E_estHatObs P M ν]
  exact abs_bias_estHat_le_exp P hΔ1 hgap M hβ hβT

end Realized

end CortezEichhornYu

/-! ### Deprecated names -/

namespace CortezEichhornYu

@[deprecated (since := "2026-12-13")]
alias condDesign := ExperimentLib.Statistics.DesignBased.reweightDesign
@[deprecated (since := "2026-12-13")]
alias E_condDesign := ExperimentLib.Statistics.DesignBased.E_reweightDesign

end CortezEichhornYu
