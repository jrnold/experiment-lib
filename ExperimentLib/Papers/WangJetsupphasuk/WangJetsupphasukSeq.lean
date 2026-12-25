/-
Wang & Jetsupphasuk (arXiv:2106.15074v5): Proposition 1, Lemma B.1 and the centering of
Theorem 1 for `T` periods, as a change of measure on treatment histories. See
`docs/notes/wang-jetsupphasuk-proof-check.md`.

Conditional on the non-treatment factors (the paper's `E[·] = E[· | F]`), confounders are
functions of the treatment history, so a design is a family of per-period kernels: in period `t`
every unit draws its treatment independently given the full past history (`SeqDesign`). Unit
`k`'s kernel may read the whole past, including other units' treatments through `L_k`; the
paper's propensity `e_k(a; V_k)` is the product of `k`'s own kernels (`SeqDesign.prop`).
Assumption 2 is `SeqDesign.Positive`; Assumption 3 (no anticipation) is `SeqDesign.adapted`.

* Prefix factorization: `sum_prod_kernel` (an adapted family of kernels sums to one over
  histories), so `SeqDesign.pmf` is a design (`SeqDesign.design`).
* Intervening on a set `A` of units replaces their kernels by point masses (`SeqDesign.doSet`);
  pointwise `p(ω) ∏_{k ∈ A} 1{ω_k = a_k}/e_k(a_k; ω) = p_do(ω)` (`pmf_mul_ipw`), given
  positivity, hence `E[∏_{k ∈ A} 1{A_k = a_k}/e_k · Y] = E_do[Y]` (`E_ipw_eq_E_do`).
* **Proposition 1, sequential**: `E_ipw_seq_eq_E_doSet` (`E[1{A_j = a} Y/e_j] = E_{do(A_j = a)}[Y]`,
  the g-formula, for every sequential design). This is `μ_{i;j}(a)` read as the nested potential
  outcome `E[Y_i(a, A_{-j}(a))]`, in which the other units' histories respond to `a` through
  their confounders, as the paper's footnotes on Table 1 describe. If `A_{-j}` is an
  independent draw ("all other units' treatment histories are generated independently from the
  policy"), `μ_{i;j}(a) = E[Y_i(a, A_{-j})]`; the two agree when no other unit's
  kernel reads unit `j`'s history (`NoFeedback`; `E_do_eq_update`,
  `E_ipw_seq_eq_E_update_of_noFeedback`, AMR level `E_ipwAMRseq_eq_amr`; own-past kernels
  `noFeedback_of_ownPast`), and differ otherwise (`ipw_seq_update_fails_diffusion`: `3/4` vs `1/2`,
  every kernel positive; that design violates Assumption 1 with the realized `A_{-j}`).
  Proposition 1 under Assumption 1 as displayed is `ipwAMR_pscore_eq_amr` in `Assumptions.lean`.
* **Lemma B.1, sequential**: `E_div_prop_mul_prop_seq`
  (`E[g(A_i, A_j)/(e_i e_j)] = ∑_{h,h'} g(h, h')` for `i ≠ j`, any positive sequential design,
  cross-unit feedback allowed) and the one-unit form `E_div_prop_seq`. The independence it
  needs is the within-period conditional independence of units given the past, which `SeqDesign`
  builds in and Assumption 1 does not imply.
* **Theorem 1, centering** (unstabilized weights): the expected Gram matrix is `∑_h m(h)m(h)'`
  (`E_gram_seq`), the expected outcome term is `∑_h m(h) μ(h; d)` (`E_num_seq`), and the MSM
  coefficients solve the resulting normal equations (`msm_normal_eq_of_saturated`).
-/
module

public import ExperimentLib.Papers.WangJetsupphasuk.WangJetsupphasuk
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

/-! ### Prefix factorization -/

section Prefix

variable {X : Type*} [Fintype X]

/-- A family of [per-period kernels](hyp:q) on histories `Fin T → X` is [adapted](goal) if the
period-`t` kernel depends only on the history before `t`. -/
def KernelAdapted {T : ℕ} (q : Fin T → (Fin T → X) → X → ℝ) : Prop :=
  ∀ t ω ω', (∀ s, s < t → ω s = ω' s) → q t ω = q t ω'

/-- **Prefix factorization.** For [a nonempty per-period space](hyp:X) and [an adapted family of
kernels](hyp:hq) that [each sum to one](hyp:h1), [the product of the kernels along a history
sums to one over all histories](goal) (sum out the last period first). -/
theorem sum_prod_kernel [Nonempty X] :
    ∀ (T : ℕ) (q : Fin T → (Fin T → X) → X → ℝ), KernelAdapted q →
      (∀ t ω, ∑ x, q t ω x = 1) → ∑ ω : Fin T → X, ∏ t, q t ω (ω t) = 1
  | 0, q, _, _ => by simp
  | T + 1, q, hq, h1 => by
    rw [← (Fin.consEquiv (fun _ => X)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    set ω₀ : Fin (T + 1) → X := fun _ => Classical.arbitrary X
    have h0 : ∀ x (ω' : Fin T → X), q 0 (Fin.cons x ω') = q 0 ω₀ :=
      fun x ω' => hq 0 _ _ (fun s hs => absurd hs (Fin.not_lt_zero s))
    simp only [h0, ← Finset.mul_sum]
    have hIH : ∀ x : X, ∑ ω' : Fin T → X, ∏ t : Fin T,
        q t.succ (Fin.cons x ω') (ω' t) = 1 := by
      intro x
      refine sum_prod_kernel T (fun t ω' => q t.succ (Fin.cons x ω')) ?_ (fun t ω' => h1 _ _)
      intro t ω1 ω2 h
      refine hq _ _ _ fun s hs => ?_
      refine Fin.cases (fun _ => rfl) (fun s' hs' => ?_) s hs
      simp only [Fin.cons_succ]
      exact h s' (Fin.succ_lt_succ_iff.mp hs')
    simp only [hIH, mul_one]
    exact h1 0 ω₀

end Prefix

/-! ### Sequential designs -/

/-- A [sequential design](goal) for [units](hyp:U) over [`T` periods](hyp:T): in period `t`
each unit `k` is treated with probability `κ k t ω true` given the history `ω` before `t`,
independently across units. `ω k t` is unit `k`'s treatment in period `t + 1`. -/
structure SeqDesign (U : Type*) [Fintype U] [DecidableEq U] (T : ℕ) where
  /-- The per-period kernel of each unit. -/
  κ : U → Fin T → (U → Fin T → Bool) → Bool → ℝ
  /-- Kernels are nonnegative. -/
  nonneg : ∀ k t ω b, 0 ≤ κ k t ω b
  /-- Kernels sum to one. -/
  sum_one : ∀ k t ω, κ k t ω true + κ k t ω false = 1
  /-- The period-`t` kernel reads only the history before `t`. -/
  adapted : ∀ k t ω ω', (∀ l, ∀ s, s < t → ω l s = ω' l s) → κ k t ω = κ k t ω'

namespace SeqDesign

variable {U : Type*} [Fintype U] [DecidableEq U] {T : ℕ} (S : SeqDesign U T)

/-- The [probability of a history](goal) `∏_t ∏_k κ_k^t(ω_k^t | past)` under [a sequential
design](hyp:S). -/
noncomputable def pmf (ω : U → Fin T → Bool) : ℝ := ∏ t, ∏ k, S.κ k t ω (ω k t)

/-- [The history probabilities sum to one](goal), by prefix factorization. -/
theorem sum_pmf : ∑ ω, S.pmf ω = 1 := by
  rw [← (Equiv.piComm (fun (_ : Fin T) (_ : U) => Bool)).sum_comp]
  have h := sum_prod_kernel (X := U → Bool) T
    (fun t ν x => ∏ k, S.κ k t (Equiv.piComm (fun (_ : Fin T) (_ : U) => Bool) ν) (x k))
    (fun t ν ν' h => by
      funext x
      simp only
      refine Finset.prod_congr rfl fun k _ => ?_
      exact congrFun (S.adapted k t _ _ fun l s hs => congrFun (h s hs) l) (x k))
    (fun t ν => by
      rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset]
      exact Finset.prod_eq_one fun k _ => by rw [Fintype.sum_bool]; exact S.sum_one k t _)
  exact h

/-- The [sequential design as a finite design](goal) on histories. -/
noncomputable def design : FiniteDesign (U → Fin T → Bool) where
  p := S.pmf
  p_nonneg _ := Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => S.nonneg _ _ _ _
  p_sum := S.sum_pmf

/-- The [propensity of the history `a` for unit `j`](goal), `e_j(a; V_j) = ∏_t κ_j^t(a_t | past
of ω)`, at [a history](hyp:ω): the paper's `e(A_j = a; V_j)` when `κ_j` reads only `V_j`. -/
noncomputable def prop (j : U) (a : Fin T → Bool) (ω : U → Fin T → Bool) : ℝ :=
  ∏ t, S.κ j t ω (a t)

/-- [The design with the units in `A` set to the histories `a`](goal): their kernels become point
masses; every other unit keeps its kernel, which may respond to the set histories. -/
def doSet (A : Finset U) (a : U → Fin T → Bool) : SeqDesign U T where
  κ k t ω b := if k ∈ A then (if b = a k t then 1 else 0) else S.κ k t ω b
  nonneg k t ω b := by
    by_cases hk : k ∈ A
    · simp only [hk, if_true]; split_ifs <;> norm_num
    · simp only [hk, if_false]; exact S.nonneg k t ω b
  sum_one k t ω := by
    by_cases hk : k ∈ A
    · simp only [hk, if_true]; cases a k t <;> simp
    · simp only [hk, if_false]; exact S.sum_one k t ω
  adapted k t ω ω' h := by
    funext b
    by_cases hk : k ∈ A
    · simp [hk]
    · simp only [hk, if_false]; rw [S.adapted k t ω ω' h]

lemma pmf_eq_prod_units (ω : U → Fin T → Bool) :
    S.pmf ω = ∏ k, ∏ t, S.κ k t ω (ω k t) := Finset.prod_comm

/-- **Change of measure.** Under [positivity for the units in `A`](hyp:hpos),
[`p(ω) ∏_{k ∈ A} 1{ω_k = a_k}/e_k(a_k; ω)` is the probability of `ω` under the design with
the units in `A` set to `a`](goal). -/
theorem pmf_mul_ipw (A : Finset U) (a : U → Fin T → Bool)
    (hpos : ∀ k ∈ A, ∀ t ω, S.κ k t ω (a k t) ≠ 0) (ω : U → Fin T → Bool) :
    S.pmf ω * ∏ k ∈ A, ((if ω k = a k then (1 : ℝ) else 0) / S.prop k (a k) ω)
      = (S.doSet A a).pmf ω := by
  rw [pmf_eq_prod_units, pmf_eq_prod_units, ← Finset.prod_mul_prod_compl A,
    ← Finset.prod_mul_prod_compl A (fun k => ∏ t, (S.doSet A a).κ k t ω (ω k t))]
  have hin : ∀ k ∈ A, (∏ t, S.κ k t ω (ω k t))
      * ((if ω k = a k then (1 : ℝ) else 0) / S.prop k (a k) ω)
      = ∏ t, (S.doSet A a).κ k t ω (ω k t) := by
    intro k hk
    simp only [doSet, hk, if_true]
    by_cases he : ω k = a k
    · rw [if_pos he, he]
      have hne : ∏ t, S.κ k t ω (a k t) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun t _ => hpos k hk t ω
      unfold prop
      rw [mul_one_div_cancel hne]
      simp
    · rw [if_neg he, zero_div, mul_zero]
      obtain ⟨t, ht⟩ := Function.ne_iff.mp he
      exact (Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])).symm
  have hout : ∀ k ∈ Aᶜ, (∏ t, S.κ k t ω (ω k t)) = ∏ t, (S.doSet A a).κ k t ω (ω k t) := by
    intro k hk
    have hk' : k ∉ A := Finset.mem_compl.mp hk
    simp [doSet, hk']
  rw [Finset.prod_congr rfl hout, mul_right_comm, ← Finset.prod_mul_distrib,
    Finset.prod_congr rfl hin]

/-- **IPW identity, any set of units.** Under [positivity for the units in `A`](hyp:hpos),
[`E[∏_{k ∈ A} 1{A_k = a_k}/e_k(a_k) · Y] = E_do[Y]`](goal) for [every statistic](hyp:Y). -/
theorem E_ipw_eq_E_do (A : Finset U) (a : U → Fin T → Bool)
    (hpos : ∀ k ∈ A, ∀ t ω, S.κ k t ω (a k t) ≠ 0) (Y : (U → Fin T → Bool) → ℝ) :
    S.design.E (fun ω => (∏ k ∈ A, ((if ω k = a k then (1 : ℝ) else 0) / S.prop k (a k) ω))
        * Y ω)
      = (S.doSet A a).design.E Y := by
  unfold FiniteDesign.E
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← mul_assoc]
  exact congrArg (· * Y ω) (S.pmf_mul_ipw A a hpos ω)

/-- **Proposition 1, sequential: the IPW term identifies the g-formula.** If [unit `j`'s kernels
give the history `a` positive probability](hyp:hpos), then [`E[1{A_j = a} Y/e_j(a)]` is the
expectation of `Y` when `j` follows `a` and every other unit follows its kernel](goal), for
[every statistic](hyp:Y). -/
theorem E_ipw_seq_eq_E_doSet (j : U) (a : Fin T → Bool) (hpos : ∀ t ω, S.κ j t ω (a t) ≠ 0)
    (Y : (U → Fin T → Bool) → ℝ) :
    S.design.E (fun ω => (if ω j = a then (1 : ℝ) else 0) * Y ω / S.prop j a ω)
      = (S.doSet {j} (fun _ => a)).design.E Y := by
  rw [← S.E_ipw_eq_E_do {j} (fun _ => a) (fun k hk t ω => by
    rw [Finset.mem_singleton.mp hk]; exact hpos t ω) Y]
  refine FiniteDesign.E_congr _ fun ω => ?_
  rw [Finset.prod_singleton]
  ring

/-- [No unit other than `j` reads `j`'s history](goal) in [a sequential design](hyp:S):
others' kernels are unchanged when only `j`'s history changes. -/
def NoFeedback (j : U) : Prop :=
  ∀ k, k ≠ j → ∀ t ω ω', (∀ l, l ≠ j → ω l = ω' l) → S.κ k t ω = S.κ k t ω'

/-- [Every kernel reads only its own unit's past](goal) (no confounder feedback across units). -/
def OwnPast : Prop := ∀ k t ω ω', ω k = ω' k → S.κ k t ω = S.κ k t ω'

/-- [Own-past kernels have no feedback](goal) onto [any unit](hyp:j). -/
theorem noFeedback_of_ownPast (h : S.OwnPast) (j : U) : S.NoFeedback j :=
  fun k hk t ω ω' hω => h k t ω ω' (hω k hk)

/-- **Without feedback the g-formula is the paper's `μ_{i;j}`.** If [no other unit reads unit
`j`'s history](hyp:hnf), [the design with `j` set to `a` gives every statistic the expectation
`E[Y(a, A_{-j})]` under the natural design](goal). -/
theorem E_do_eq_update (j : U) (hnf : S.NoFeedback j) (a : Fin T → Bool)
    (Y : (U → Fin T → Bool) → ℝ) :
    (S.doSet {j} (fun _ => a)).design.E Y = S.design.E (fun ω => Y (Function.update ω j a)) := by
  rw [E_update_eq_sum]
  unfold FiniteDesign.E design
  simp only
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hω : ω j = a
  · rw [if_pos hω]
    congr 1
    -- the do-probability is the others' kernel product, and `j`'s kernels sum to one
    have hQ : ∀ h : Fin T → Bool, S.pmf (Function.update ω j h)
        = (∏ t, S.κ j t (Function.update ω j h) (h t))
          * ∏ k ∈ univ.erase j, ∏ t, S.κ k t ω (ω k t) := by
      intro h
      rw [pmf_eq_prod_units, ← Finset.mul_prod_erase univ _ (Finset.mem_univ j)]
      simp only [Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun k hk => Finset.prod_congr rfl fun t _ => ?_
      have hkj := Finset.ne_of_mem_erase hk
      rw [Function.update_of_ne hkj, hnf k hkj t _ ω fun l hl => Function.update_of_ne hl _ _]
    have hJ : ∑ h : Fin T → Bool, ∏ t, S.κ j t (Function.update ω j h) (h t) = 1 := by
      refine sum_prod_kernel T (fun t h b => S.κ j t (Function.update ω j h) b) ?_ ?_
      · intro t h h' hh
        refine S.adapted j t _ _ fun l s hs => ?_
        by_cases hl : l = j
        · subst hl; simp [hh s hs]
        · simp [Function.update_of_ne hl]
      · intro t h; rw [Fintype.sum_bool]; exact S.sum_one j t _
    simp only [hQ, ← Finset.sum_mul, hJ, one_mul]
    rw [pmf_eq_prod_units, ← Finset.mul_prod_erase univ _ (Finset.mem_univ j)]
    simp only [doSet, Finset.mem_singleton, if_true, hω]
    rw [Finset.prod_eq_one (fun t _ => by simp), one_mul]
    refine Finset.prod_congr rfl fun k hk => ?_
    simp [Finset.ne_of_mem_erase hk]
  · rw [if_neg hω]
    obtain ⟨t, ht⟩ := Function.ne_iff.mp hω
    have : (S.doSet {j} (fun _ => a)).pmf ω = 0 := by
      rw [pmf_eq_prod_units]
      refine Finset.prod_eq_zero (Finset.mem_univ j) (Finset.prod_eq_zero (Finset.mem_univ t) ?_)
      simp [doSet, ht]
    rw [this, zero_mul]

/-- **Proposition 1, sequential, without feedback.** If [no other unit reads unit `j`'s
history](hyp:hnf) and [`j`'s kernels give `a` positive probability](hyp:hpos), [the IPW term is
unbiased for `E[Y(a, A_{-j})]`](goal); for `Y = Y_i` this is the paper's `μ_{i;j}(a)`
(`margPO`). -/
theorem E_ipw_seq_eq_E_update_of_noFeedback (j : U) (hnf : S.NoFeedback j) (a : Fin T → Bool)
    (hpos : ∀ t ω, S.κ j t ω (a t) ≠ 0) (Y : (U → Fin T → Bool) → ℝ) :
    S.design.E (fun ω => (if ω j = a then (1 : ℝ) else 0) * Y ω / S.prop j a ω)
      = S.design.E (fun ω => Y (Function.update ω j a)) := by
  rw [S.E_ipw_seq_eq_E_doSet j a hpos, S.E_do_eq_update j hnf]

/-- The [sequential IPW estimator of the AMR](goal) `(1/N) ∑_j 1{A_j = a} μ_j(d)/e_j(a; V_j)`
for [proximity sets](hyp:Ω), [potential outcomes](hyp:y), [a history](hyp:a) and [an observed
history](hyp:ω). -/
noncomputable def ipwAMRseq (Ω : U → Finset U) (y : U → (U → Fin T → Bool) → ℝ)
    (a : Fin T → Bool) (ω : U → Fin T → Bool) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ j,
    (if ω j = a then (1 : ℝ) else 0) * transOutcome Ω y j ω / S.prop j a ω

/-- **Proposition 1 (eq. (7)), `T` periods.** If [no unit's kernel reads another unit's
history](hyp:hnf) and [every unit's kernels give `a` positive probability](hyp:hpos), [the
sequential IPW estimator is unbiased for the AMR](goal) `μ(a; d)`. -/
theorem E_ipwAMRseq_eq_amr (hnf : ∀ j, S.NoFeedback j) (a : Fin T → Bool)
    (hpos : ∀ j t ω, S.κ j t ω (a t) ≠ 0) (Ω : U → Finset U)
    (y : U → (U → Fin T → Bool) → ℝ) :
    S.design.E (S.ipwAMRseq Ω y a) = amr S.design y Ω a := by
  unfold ipwAMRseq amr
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [S.E_ipw_seq_eq_E_update_of_noFeedback j (hnf j) a (hpos j)]
  unfold transOutcome amrUnit margPO
  exact E_proxAvg _ Ω (fun i ω => y i (Function.update ω j a)) j

/-- **Lemma 1, sequential.** For [two different units](hyp:hij) whose [kernels are
positive](hyp:hpos), [`E[g(A_i, A_j)/(e_i(A_i) e_j(A_j))] = ∑_{h, h'} g(h, h')](goal), in every
sequential design: given the past, units draw independently within a period. -/
theorem E_div_prop_mul_prop_seq {i j : U} (hij : i ≠ j) (hpos : ∀ k t ω b, S.κ k t ω b ≠ 0)
    (g : (Fin T → Bool) → (Fin T → Bool) → ℝ) :
    S.design.E (fun ω => g (ω i) (ω j) / (S.prop i (ω i) ω * S.prop j (ω j) ω))
      = ∑ h, ∑ h', g h h' := by
  have hpt : ∀ ω, g (ω i) (ω j) / (S.prop i (ω i) ω * S.prop j (ω j) ω)
      = ∑ h, ∑ h', g h h' * ∏ k ∈ ({i, j} : Finset U),
          ((if ω k = (Function.update (fun _ => h') i h) k then (1 : ℝ) else 0)
            / S.prop k ((Function.update (fun _ => h') i h) k) ω) := by
    intro ω
    simp only [Finset.prod_pair hij, Function.update_self, Function.update_of_ne (Ne.symm hij)]
    rw [Finset.sum_eq_single (ω i)]
    · rw [Finset.sum_eq_single (ω j)]
      · simp only [if_true]; ring
      · intro h' _ hh'; simp [Ne.symm hh']
      · simp
    · intro h _ hh
      exact Finset.sum_eq_zero fun h' _ => by simp [Ne.symm hh]
    · simp
  rw [FiniteDesign.E_congr _ hpt, FiniteDesign.E_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [FiniteDesign.E_sum]
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [FiniteDesign.E_const_mul]
  have := S.E_ipw_eq_E_do {i, j} (Function.update (fun _ => h') i h)
    (fun k _ t ω => hpos k t ω _) (fun _ => 1)
  simp only [mul_one, FiniteDesign.E_const] at this
  rw [this, mul_one]

/-- **Lemma 1, one unit.** With [positive kernels](hyp:hpos), [`E[f(A_i)/e_i(A_i)] =
∑_h f(h)`](goal). -/
theorem E_div_prop_seq (i : U) (hpos : ∀ k t ω b, S.κ k t ω b ≠ 0) (f : (Fin T → Bool) → ℝ) :
    S.design.E (fun ω => f (ω i) / S.prop i (ω i) ω) = ∑ h, f h := by
  have hpt : ∀ ω, f (ω i) / S.prop i (ω i) ω
      = ∑ h, f h * ∏ k ∈ ({i} : Finset U),
          ((if ω k = (fun _ => h) k then (1 : ℝ) else 0) / S.prop k ((fun _ => h) k) ω) := by
    intro ω
    simp only [Finset.prod_singleton]
    rw [Finset.sum_eq_single (ω i)]
    · simp only [if_true]; ring
    · intro h _ hh; simp [Ne.symm hh]
    · simp
  rw [FiniteDesign.E_congr _ hpt, FiniteDesign.E_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [FiniteDesign.E_const_mul]
  have := S.E_ipw_eq_E_do {i} (fun _ => h) (fun k _ t ω => hpos k t ω _) (fun _ => 1)
  simp only [mul_one, FiniteDesign.E_const] at this
  rw [this, mul_one]

/-- **Assumption 2 (positivity)** for [a sequential design](hyp:S): [every kernel gives both
treatments positive probability](goal) after every history. The paper bounds the propensities
inside `(1 − η, η)`; only nonvanishing is used in the exact results. -/
def Positive : Prop := ∀ k t ω b, S.κ k t ω b ≠ 0

/-! #### Theorem 1: the centering of the WLS estimator -/

/-- The [saturated-MSM regressor](goal) `m(h)_S = ∏_{t ∈ S} h_t = 1{S ⊆ treated periods of h}`
for [a set of periods](hyp:P) and [a history](hyp:h). -/
def msmReg (P : Finset (Fin T)) (h : Fin T → Bool) : ℝ := if ∀ t ∈ P, h t = true then 1 else 0

/-- **Theorem 1, the Gram term.** Under [positivity](hyp:hpos), with the unstabilized weights
`1/e_j`, [the expected Gram matrix `E[(1/N) ∑_j m(A_j) m(A_j)'/e_j]` is `∑_h m(h) m(h)'`](goal),
entry by entry, for [every pair of regressors](hyp:P,P'), in every sequential design (feedback
allowed). -/
theorem E_gram_seq [Nonempty U] (hpos : S.Positive) (P P' : Finset (Fin T)) :
    S.design.E (fun ω => (1 / (Fintype.card U : ℝ))
        * ∑ j, msmReg P (ω j) * msmReg P' (ω j) / S.prop j (ω j) ω)
      = ∑ h, msmReg P h * msmReg P' h := by
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  simp only [fun j => S.E_div_prop_seq j hpos (fun h => msmReg P h * msmReg P' h)]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, one_div,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

/-- **Theorem 1, the outcome term.** If [no unit's kernel reads another unit's history](hyp:hnf)
and [the design is positive](hyp:hpos), [`E[(1/N) ∑_j m(A_j) μ_j(d)/e_j] = ∑_h m(h) μ(h; d)`](goal)
for [every regressor](hyp:P): the printed limit of `(1/N) ∑ᵢ Zᵢ(d)Yᵢ` with unstabilized
weights. -/
theorem E_num_seq (hnf : ∀ j, S.NoFeedback j) (hpos : S.Positive) (P : Finset (Fin T))
    (Ω : U → Finset U) (y : U → (U → Fin T → Bool) → ℝ) :
    S.design.E (fun ω => (1 / (Fintype.card U : ℝ))
        * ∑ j, msmReg P (ω j) * transOutcome Ω y j ω / S.prop j (ω j) ω)
      = ∑ h, msmReg P h * amr S.design y Ω h := by
  have hpt : ∀ ω, (1 / (Fintype.card U : ℝ))
        * ∑ j, msmReg P (ω j) * transOutcome Ω y j ω / S.prop j (ω j) ω
      = ∑ h, msmReg P h * S.ipwAMRseq Ω y h ω := by
    intro ω
    unfold ipwAMRseq
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (ω j)]
    · simp only [if_true]; ring
    · intro h _ hh; simp [Ne.symm hh]
    · simp
  rw [FiniteDesign.E_congr _ hpt, FiniteDesign.E_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [FiniteDesign.E_const_mul, S.E_ipwAMRseq_eq_amr hnf h (fun j t ω => hpos j t ω _) Ω y]

/-- **Theorem 1, the population normal equations.** If [`β` reproduces the AMRs through the
saturated MSM](hyp:hβ) (`m(h)'β = μ(h; d)` for every history), then [`β` solves the population
normal equations `E[Gram] β = E[outcome term]`](goal) of the WLS estimator with unstabilized
weights (`E_gram_seq`, `E_num_seq`). With `msmEval_bijective` such a `β` exists and is unique, so
the population normal equations are solved by the MSM coefficients of eq. (5). -/
theorem msm_normal_eq_of_saturated (μ : (Fin T → Bool) → ℝ) (β : Finset (Fin T) → ℝ)
    (hβ : ∀ h, ∑ P, msmReg P h * β P = μ h) (P : Finset (Fin T)) :
    ∑ P', (∑ h, msmReg P h * msmReg P' h) * β P' = ∑ h, msmReg P h * μ h := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← hβ h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun P' _ => by ring

end SeqDesign

/-! ### Confounder spillovers separate the two readings of `μ_{i;j}` -/

/-- Sum over `Fin 2`-indexed tuples as a double sum. -/
lemma sum_fin_two_fun {X : Type*} [Fintype X] (f : (Fin 2 → X) → ℝ) :
    ∑ ω, f ω = ∑ x, ∑ y, f ![x, y] := by
  rw [← (piFinTwoEquiv fun _ => X).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  congr 1

/-- **Confounder-spillover example** (two units, two periods). Unit `0` flips a fair coin in each
period. Unit `1` flips a fair coin in period 1; in period 2 its confounder is unit `0`'s period-1
treatment (`L_1^{(2)} = A_0^{(1)}`, as the equations of Appendix A.1 allow, though their
independence line does not) and it is
treated with probability `3/4` if `A_0^{(1)} = 1`, else `1/4`. Every propensity is positive. -/
noncomputable def diffDesign : SeqDesign (Fin 2) 2 where
  κ k t ω b := if k = 1 ∧ t = 1 then
      (if b = ω 0 0 then 3 / 4 else 1 / 4) else 1 / 2
  nonneg k t ω b := by split_ifs <;> norm_num
  sum_one k t ω := by
    by_cases h1 : k = 1 ∧ t = 1
    · rw [if_pos h1, if_pos h1]
      cases ω 0 0 <;> norm_num
    · rw [if_neg h1, if_neg h1]; norm_num
  adapted k t ω ω' h := by
    funext b
    by_cases hkt : k = 1 ∧ t = 1
    · obtain ⟨rfl, rfl⟩ := hkt
      simp [h 0 0 (by decide)]
    · simp [hkt]

/-- **The two readings of `μ_{i;j}` differ under confounder spillovers.** In `diffDesign`, with
`Y = A_1^{(2)}` and unit `0` set to the history `a = (1, 1)`: [the IPW expectation
`E[1{A_0 = a} Y/e_0(a)]` is `3/4`, while `E[Y(a, A_{-0})]` with `A_{-0}` drawn from the policy is
`1/2`](goal). The IPW term identifies the nested reading (`E_ipw_seq_eq_E_doSet`), in which unit 1's
period-2 confounder responds to `a`. -/
theorem ipw_seq_update_fails_diffusion :
    diffDesign.design.E (fun ω => (if ω 0 = (fun _ => true) then (1 : ℝ) else 0)
        * (if ω 1 1 then 1 else 0) / diffDesign.prop 0 (fun _ => true) ω) = 3 / 4
      ∧ diffDesign.design.E (fun ω => if (Function.update ω 0 (fun _ => true)) 1 1
          then (1 : ℝ) else 0) = 1 / 2 := by
  refine ⟨?_, ?_⟩
  · rw [diffDesign.E_ipw_seq_eq_E_doSet 0 (fun _ => true) (fun t ω => by
      simp only [diffDesign]; split_ifs <;> norm_num)]
    simp only [FiniteDesign.E, SeqDesign.design, SeqDesign.pmf, SeqDesign.doSet, diffDesign,
      sum_fin_two_fun, Fintype.sum_bool, Fin.prod_univ_two]
    norm_num
  · simp only [FiniteDesign.E, SeqDesign.design, SeqDesign.pmf, diffDesign, sum_fin_two_fun,
      Fintype.sum_bool, Fin.prod_univ_two, Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
    norm_num

end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.SeqDesign

@[deprecated (since := "2026-12-13")] alias wj_prop1_seq := E_ipw_seq_eq_E_doSet
@[deprecated (since := "2026-12-13")]
alias wj_prop1_seq_noFeedback := E_ipw_seq_eq_E_update_of_noFeedback
@[deprecated (since := "2026-12-13")] alias wj_prop1_seq_amr := E_ipwAMRseq_eq_amr
@[deprecated (since := "2026-12-13")] alias wj_lemma1_seq := E_div_prop_mul_prop_seq
@[deprecated (since := "2026-12-13")] alias wj_thm1_normal_eq := msm_normal_eq_of_saturated

end ExperimentLib.SeqDesign

namespace ExperimentLib

@[deprecated (since := "2026-12-13")]
alias wj_prop1_diffusion_counterexample := ipw_seq_update_fails_diffusion

end ExperimentLib
