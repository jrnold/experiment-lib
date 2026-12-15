/-
Cortez, Eichhorn & Yu (arXiv:2205.14552v4), §3: the staggered rollout Bernoulli design
BRD(`p`).

The paper draws `u_i ~ U[0, 1]` and treats unit `i` at stage `t` when `u_i ≤ p_t`. Only the
stage at which `u_i` first falls below the schedule matters, so the finite model draws each
unit's *entry stage* independently:

* `Schedule T`: treatment probabilities `p_0 ≤ p_1 ≤ ⋯ ≤ p_T` in `[0, 1]` (stored as a
  monotone `p : ℕ → ℝ`; values after `T` are never read). Distinct probabilities are a separate
  hypothesis where needed; ties are allowed here.
* `Schedule.stageDesign`: the law of the entry stage `v ∈ {0, …, T + 1}` (`T + 1` = never
  treated), `P(v) = p_v − p_{v−1}` (with `p_{−1} = 0`) and `P(T + 1) = 1 − p_T`.
* `Schedule.design`: independent entry stages for all units (a product design).
* `treat t s`: the stage-`t` treatment vector `z^t_i = [v_i ≤ t]`, monotone in `t` (`treat_mono`).
* `E_ind`, `E_ind_mul`: `P(v ≤ t) = p_t` and `P(v ≤ t, v ≤ t') = p_{min(t,t')}`.
* `E_mono`: the stage-`t` marginal is Bernoulli(`p_t`), `E[∏_{j ∈ S} z^t_j] = p_t^{|S|}`.
* `E_mono_mul`: `E[∏_S z^t ∏_{S'} z^{t'}] = p_{min}^{|S ∩ S'|} p_t^{|S \ S'|} p_{t'}^{|S' \ S|}`.
-/
module

public import ExperimentLib.Papers.CortezEichhornYu.Model
public import Causalean.Stat.FiniteDesign.Product
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

set_option linter.unusedSectionVars false

namespace CortezEichhornYu

/-- A [staggered rollout schedule](goal) with [`T + 1` stages](hyp:T): [treatment
probabilities](hyp:p) that [start nonnegative](hyp:p0), [never decrease](hyp:p_mono) and [end at
most one](hyp:pT). -/
structure Schedule (T : ℕ) where
  /-- The stage-`t` treatment probability `p_t`. -/
  p : ℕ → ℝ
  p0 : 0 ≤ p 0
  p_mono : Monotone p
  pT : p T ≤ 1

namespace Schedule

variable {T : ℕ} (P : Schedule T)

lemma p_nonneg (t : ℕ) : 0 ≤ P.p t := le_trans P.p0 (P.p_mono (Nat.zero_le t))

lemma p_le_one {t : ℕ} (ht : t ≤ T) : P.p t ≤ 1 := le_trans (P.p_mono ht) P.pT

/-- The [cumulative entry probability](goal) `F(k) = P(v < k)`. -/
noncomputable def cdf (k : ℕ) : ℝ := if k = 0 then 0 else if k ≤ T + 1 then P.p (k - 1) else 1

lemma cdf_mono_succ (k : ℕ) : P.cdf k ≤ P.cdf (k + 1) := by
  unfold cdf
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [P.p0]
  · have hk0 : k ≠ 0 := by omega
    simp only [hk0, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    by_cases h1 : k + 1 ≤ T + 1
    · have h2 : k ≤ T + 1 := by omega
      simp only [h1, h2, ↓reduceIte]
      exact P.p_mono (by omega)
    · by_cases h2 : k ≤ T + 1
      · simp only [h1, h2, ↓reduceIte]
        exact P.p_le_one (by omega)
      · simp only [h1, h2, ↓reduceIte, le_refl]

/-- The [entry-stage mass](goal) `P(v) = F(v + 1) − F(v)`. -/
noncomputable def mass (v : ℕ) : ℝ := P.cdf (v + 1) - P.cdf v

lemma sum_mass (m : ℕ) : ∑ v ∈ range m, P.mass v = P.cdf m := by
  unfold mass
  rw [Finset.sum_range_sub (fun k => P.cdf k)]
  simp [cdf]

/-- The [entry-stage design](goal): stage `v ∈ {0, …, T + 1}` with probability
`F(v + 1) − F(v)`. -/
noncomputable def stageDesign : FiniteDesign (Fin (T + 2)) where
  p v := P.mass v
  p_nonneg v := sub_nonneg.mpr (P.cdf_mono_succ v)
  p_sum := by
    rw [Fin.sum_univ_eq_sum_range (fun v => P.mass v), sum_mass]
    simp [cdf]

/-- The [staggered rollout Bernoulli design](goal) on [the units](hyp:U): independent entry
stages. -/
noncomputable def design (U : Type*) [Fintype U] [DecidableEq U] :
    FiniteDesign (U → Fin (T + 2)) :=
  prodDesign fun _ : U => P.stageDesign

end Schedule

/-- The [stage-`t` treatment indicator](goal) of [an entry stage](hyp:v): `[v ≤ t]`. -/
def ind {T : ℕ} (t : ℕ) (v : Fin (T + 2)) : ℝ := if (v : ℕ) ≤ t then 1 else 0

/-- The [stage-`t` treatment vector](goal) `z^t_i = [v_i ≤ t]` of [entry stages](hyp:s). -/
def treat {U : Type*} {T : ℕ} (t : ℕ) (s : U → Fin (T + 2)) : U → Bool :=
  fun i => decide ((s i : ℕ) ≤ t)

/-- Treatment is [monotone across stages](goal): [a unit treated at stage `t`](hyp:h) is treated
at every [later stage](hyp:htt'). -/
theorem treat_mono {U : Type*} {T : ℕ} {t t' : ℕ} (htt' : t ≤ t') (s : U → Fin (T + 2)) (i : U)
    (h : treat t s i = true) : treat t' s i = true := by
  simp only [treat, decide_eq_true_eq] at *
  omega

lemma mono_treat {U : Type*} {T : ℕ} (S : Finset U) (t : ℕ) (s : U → Fin (T + 2)) :
    mono S (treat t s) = ∏ j ∈ S, ind t (s j) := by
  unfold mono treat ind
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : (s j : ℕ) ≤ t <;> simp [h]

lemma ind_mul_ind {T : ℕ} (t t' : ℕ) (v : Fin (T + 2)) :
    ind t v * ind t' v = ind (min t t') v := by
  unfold ind
  by_cases h1 : (v : ℕ) ≤ t <;> by_cases h2 : (v : ℕ) ≤ t' <;>
    simp [h1, h2, le_min_iff]

namespace Schedule

variable {T : ℕ} (P : Schedule T)

/-- [`P(v ≤ t) = p_t`](goal) for [a stage `t ≤ T`](hyp:ht). -/
theorem E_ind {t : ℕ} (ht : t ≤ T) : P.stageDesign.E (ind t) = P.p t := by
  unfold FiniteDesign.E stageDesign ind
  simp only [mul_ite, mul_one, mul_zero]
  rw [Fin.sum_univ_eq_sum_range (fun v => if v ≤ t then P.mass v else 0), ← Finset.sum_filter]
  have : (range (T + 2)).filter (· ≤ t) = range (t + 1) := by
    ext v; simp; omega
  rw [this, sum_mass]
  simp [cdf, show t + 1 ≤ T + 1 by omega]

/-- [`P(v ≤ t, v ≤ t') = p_{min(t, t')}`](goal) for [a stage `t ≤ T`](hyp:ht). -/
theorem E_ind_mul {t : ℕ} (t' : ℕ) (ht : t ≤ T) :
    P.stageDesign.E (fun v => ind t v * ind t' v) = P.p (min t t') := by
  simp only [ind_mul_ind]
  exact P.E_ind (le_trans (min_le_left _ _) ht)

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The per-unit factor of a product of two monomials. -/
lemma prod_two_monos (S S' : Finset U) (t t' : ℕ) (s : U → Fin (T + 2)) :
    mono S (treat t s) * mono S' (treat t' s)
      = ∏ j, ((if j ∈ S then ind t (s j) else 1) * (if j ∈ S' then ind t' (s j) else 1)) := by
  rw [Finset.prod_mul_distrib, mono_treat, mono_treat, Finset.prod_ite_mem, Finset.prod_ite_mem,
    Finset.univ_inter, Finset.univ_inter]

/-- **Joint moments of the staggered design.** For [stages `t, t' ≤ T`](hyp:ht,ht') and [two
sets of units](hyp:S,S'), [`E[∏_S z^t ∏_{S'} z^{t'}] = p_{min(t,t')}^{|S ∩ S'|} p_t^{|S \ S'|}
p_{t'}^{|S' \ S|}`](goal). -/
theorem E_mono_mul (S S' : Finset U) {t t' : ℕ} (ht : t ≤ T) (ht' : t' ≤ T) :
    (P.design U).E (fun s => mono S (treat t s) * mono S' (treat t' s))
      = P.p (min t t') ^ (S ∩ S').card * P.p t ^ (S \ S').card * P.p t' ^ (S' \ S).card := by
  simp only [prod_two_monos]
  unfold design
  rw [FiniteDesign.E_prod_prod (fun _ : U => P.stageDesign)
    (fun j v => (if j ∈ S then ind t v else 1) * (if j ∈ S' then ind t' v else 1))]
  have hj : ∀ j : U, P.stageDesign.E
      (fun v => (if j ∈ S then ind t v else 1) * (if j ∈ S' then ind t' v else 1))
      = (if j ∈ S ∩ S' then P.p (min t t') else 1) * (if j ∈ S \ S' then P.p t else 1)
          * (if j ∈ S' \ S then P.p t' else 1) := by
    intro j
    by_cases h1 : j ∈ S <;> by_cases h2 : j ∈ S'
    · simp [h1, h2, P.E_ind_mul t' ht]
    · simp [h1, h2, P.E_ind ht]
    · simp [h1, h2, P.E_ind ht']
    · simp [h1, h2]
  simp only [hj, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const]

/-- **Stage marginals.** The stage-`t` assignment is Bernoulli(`p_t`): [`E[∏_{j ∈ S} z^t_j] =
p_t^{|S|}`](goal) for [a stage `t ≤ T`](hyp:ht). -/
theorem E_mono (S : Finset U) {t : ℕ} (ht : t ≤ T) :
    (P.design U).E (fun s => mono S (treat t s)) = P.p t ^ S.card := by
  have h := P.E_mono_mul S ∅ ht ht
  simp only [mono, Finset.prod_empty, mul_one, Finset.inter_empty, Finset.card_empty, pow_zero,
    one_mul, Finset.sdiff_empty, Finset.empty_sdiff] at h
  simpa [mono] using h

end Schedule

end CortezEichhornYu
