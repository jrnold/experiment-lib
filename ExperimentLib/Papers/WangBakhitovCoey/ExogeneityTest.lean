/-
Wang, Bakhitov & Coey (arXiv:2410.09267v2), §3, "Detecting general departures from edge
exogeneity": the randomization test built on the binomial log likelihood
`W = ∑_a log[C(n_a, k_a) p^{k_a} (1 − p)^{n_a − k_a}]`, where `n_a` is the realized degree of `a`
and `k_a` its number of treated neighbours.

* `upperQuantile_strict_valid`: for any finite design and statistic, "reject if `S > c_α`" has
  size at most `α`. `exog_upper_rule_valid`: so the printed test ("reject if `W` is larger than
  the upper `α` quantile") is valid. `strict_quantile_test_valid`: the same repair of Theorem 3's
  printed rule, `|μ̃| > c_α` in place of `|μ̃| ≥ c_α`.
* `exog_upper_rule_power_zero` (**the power claim fails**): in the paper's own example, where edges
  form iff the randomization unit is treated, and with `p ≤ 1/2`, the observed `W` is the minimum
  of its null support, so the printed test never rejects, for every `α < 1` and every graph size.
* `exog_two_sided_valid`, `exog_two_sided_power` (**repair**): the test that looks at both tails is
  valid, and in the same example it rejects once `2(p^d + (1 − p)^d) ≤ α`, `d` the number of
  treated units.
-/
module

public import ExperimentLib.Papers.WangBakhitovCoey.Test
public import Causalean.Experimentation.DesignBased.InProb

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace WangBakhitovCoey

open Bipartite (ind ind_true ind_false)

/-! ### Strict quantile rules -/

section Quantile

variable {Ω : Type*} [Fintype Ω]

/-- The set whose infimum is the upper quantile is nonempty for `α ≥ 0`. -/
lemma upperQuantile_set_nonempty (D : FiniteDesign Ω) (S : Ω → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    {c : ℝ | (by classical exact D.Pr (fun ω => c < S ω)) ≤ α}.Nonempty := by
  classical
  refine ⟨∑ ω, |S ω|, ?_⟩
  have hle : ∀ ω, ¬ ∑ ω', |S ω'| < S ω := fun ω => not_lt.2 ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun ω' => |S ω'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ ω)))
  have h0 : D.Pr (fun ω => ∑ ω', |S ω'| < S ω) = 0 := by
    unfold FiniteDesign.Pr
    rw [D.E_congr (Y := fun _ => 0) fun ω => ?_, D.E_const]
    simp only [FiniteDesign.ind, ite_eq_right (hle ω)]
  exact h0.le.trans hα

/-- **Strict quantile rules are valid.** For [any finite design](hyp:D), [any statistic](hyp:S)
and [any level `α ≥ 0`](hyp:hα), [rejecting when `S` is strictly larger than its upper `α` quantile
has probability at most `α`](goal). -/
theorem upperQuantile_strict_valid (D : FiniteDesign Ω) (S : Ω → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    (by classical exact D.Pr (fun ω => upperQuantile D S α < S ω)) ≤ α := by
  classical
  set T := univ.filter fun ω => upperQuantile D S α < S ω with hTdef
  rcases T.eq_empty_or_nonempty with hT | hT
  · have hno : ∀ ω, ¬ upperQuantile D S α < S ω := fun ω h => by
      have : ω ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
      rw [hT] at this
      exact Finset.notMem_empty ω this
    have h0 : D.Pr (fun ω => upperQuantile D S α < S ω) = 0 := by
      unfold FiniteDesign.Pr
      rw [D.E_congr (Y := fun _ => 0) fun ω => ?_, D.E_const]
      simp only [FiniteDesign.ind, ite_eq_right (hno ω)]
    exact h0.le.trans hα
  · obtain ⟨ω₀, hω₀, hmin⟩ := T.exists_min_image S hT
    have hq : upperQuantile D S α < S ω₀ := (Finset.mem_filter.1 hω₀).2
    obtain ⟨c, hc, hcS⟩ := exists_lt_of_csInf_lt (upperQuantile_set_nonempty D S hα) hq
    refine le_trans (D.Pr_mono _ _ fun ω hω => ?_) hc
    exact hcS.trans_le (hmin ω (Finset.mem_filter.2 ⟨Finset.mem_univ _, hω⟩))

/-- [A statistic that is minimal at `ω`](hyp:hmin) [never exceeds its upper `α` quantile
there](goal), for [`0 ≤ α < 1`](hyp:hα,hα1). -/
theorem not_upperQuantile_lt_of_forall_le (D : FiniteDesign Ω) (S : Ω → ℝ) {α : ℝ} (hα : 0 ≤ α)
    (hα1 : α < 1) {ω : Ω} (hmin : ∀ ω', S ω ≤ S ω') : ¬ upperQuantile D S α < S ω := by
  classical
  refine not_lt.2 (le_csInf (upperQuantile_set_nonempty D S hα) fun c hc => ?_)
  by_contra h
  have h1 : D.Pr (fun ω' => c < S ω') = 1 := by
    unfold FiniteDesign.Pr
    rw [D.E_congr (Y := fun _ => 1) fun ω' => ?_, D.E_const]
    simp only [FiniteDesign.ind, ite_eq_left ((not_le.1 h).trans_le (hmin ω'))]
  have hc' : D.Pr (fun ω' => c < S ω') ≤ α := hc
  linarith

/-- The [two-sided randomization p-value](goal): twice the smaller of the two one-sided ones. -/
noncomputable def pvalTwo (D : FiniteDesign Ω) (S : Ω → ℝ) (ω : Ω) : ℝ :=
  2 * min (pval D S ω) (pval D (fun ω' => -S ω') ω)

/-- **Two-sided randomization tests are valid**: [`Pr[p₂(ω) ≤ α] ≤ α`](goal) for [any finite
design](hyp:D), [any statistic](hyp:S) and [any `α ≥ 0`](hyp:hα). -/
theorem pvalTwo_valid (D : FiniteDesign Ω) (S : Ω → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    (by classical exact D.Pr (fun ω => pvalTwo D S ω ≤ α)) ≤ α := by
  classical
  have h1 := pval_valid D S (div_nonneg hα zero_le_two)
  have h2 := pval_valid D (fun ω => -S ω) (div_nonneg hα zero_le_two)
  have h3 : D.Pr (fun ω => pvalTwo D S ω ≤ α)
      ≤ D.Pr (fun ω => pval D S ω ≤ α / 2 ∨ pval D (fun ω' => -S ω') ω ≤ α / 2) := by
    refine D.Pr_mono _ _ fun ω hω => ?_
    unfold pvalTwo at hω
    exact min_le_iff.1 (by linarith)
  have h4 := FiniteDesign.Pr_or_le D (fun ω => pval D S ω ≤ α / 2)
    (fun ω => pval D (fun ω' => -S ω') ω ≤ α / 2)
  linarith

end Quantile

/-! ### Theorem 3 with a strict inequality -/

variable {A R : Type*} [Fintype A] [Fintype R] [DecidableEq R]

/-- **Theorem 3, validity, with `>` for `≥`.** Under [the sharp null `β ≡ 0`](hyp:α), the observed
statistic [equals the one computed from the imputed outcomes `y_a = α_a`, and rejecting when `|μ̃|`
is strictly larger than the upper `α'` quantile of its null law is a level-`α'` test](goal). -/
theorem strict_quantile_test_valid (D : FiniteDesign (R → Bool))
    (E : A → R → (R → Bool) → Bool) (w u c : A → R → ℝ) (α : A → ℝ) {α' : ℝ} (hα : 0 ≤ α') :
    (∀ z, muTilde D E w u c (yLin E w α (fun _ => 0)) z = muTilde D E w u c (fun a _ => α a) z)
      ∧
      (by classical exact D.Pr (fun z =>
        upperQuantile D (fun z' => |muTilde D E w u c (fun a _ => α a) z'|) α'
          < |muTilde D E w u c (fun a _ => α a) z|)) ≤ α' :=
  ⟨(pval_test_valid D E w u c α hα).1, upperQuantile_strict_valid D _ hα⟩

/-! ### The binomial log likelihood of §3 -/

/-- The [realized degree](goal) `n_a = ∑_r e_ar`. -/
def deg (e : A → R → Bool) (a : A) : ℕ := (univ.filter fun r => e a r = true).card

/-- The [number of treated edges](goal) `k_a = ∑_r e_ar T_r`. -/
def treatedDeg (e : A → R → Bool) (z : R → Bool) (a : A) : ℕ :=
  (univ.filter fun r => e a r = true ∧ z r = true).card

/-- The [number of untreated edges](goal) `∑_r e_ar (1 − T_r)`. -/
def controlDeg (e : A → R → Bool) (z : R → Bool) (a : A) : ℕ :=
  (univ.filter fun r => e a r = true ∧ z r = false).card

/-- The [binomial probability of unit `a`'s number of treated edges](goal),
`C(n_a, k_a) p^{k_a} (1 − p)^{n_a − k_a}`. -/
noncomputable def binomTerm (p : ℝ) (z : R → Bool) (e : A → R → Bool) (a : A) : ℝ :=
  ((deg e a).choose (treatedDeg e z a) : ℝ) * p ^ treatedDeg e z a * (1 - p) ^ controlDeg e z a

/-- The [test statistic of §3](goal),
`W(T, e) = ∑_a log[C(n_a, k_a) p^{k_a} (1 − p)^{n_a − k_a}]`. -/
noncomputable def binomLL (p : ℝ) (z : R → Bool) (e : A → R → Bool) : ℝ :=
  ∑ a, Real.log (binomTerm p z e a)

omit [Fintype A] [DecidableEq R] in
lemma treatedDeg_add_controlDeg (e : A → R → Bool) (z : R → Bool) (a : A) :
    treatedDeg e z a + controlDeg e z a = deg e a := by
  classical
  unfold treatedDeg controlDeg deg
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext r
    cases h : z r <;> simp [h]
  · refine Finset.disjoint_left.2 fun r h1 h2 => ?_
    have h1' := (Finset.mem_filter.1 h1).2.2
    have h2' := (Finset.mem_filter.1 h2).2.2
    rw [h1'] at h2'
    exact Bool.noConfusion h2'

omit [Fintype A] [DecidableEq R] in
/-- When every realized neighbour is treated the term is `p^{n_a}`. -/
lemma binomTerm_of_all_treated (p : ℝ) {z : R → Bool} {e : A → R → Bool} {a : A}
    (h : ∀ r, e a r = true → z r = true) : binomTerm p z e a = p ^ deg e a := by
  have hk : treatedDeg e z a = deg e a := by
    unfold treatedDeg deg
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hr => hr.1, fun hr => ⟨hr, h r hr⟩⟩
  have hc : controlDeg e z a = 0 := by
    have := treatedDeg_add_controlDeg e z a
    omega
  unfold binomTerm
  rw [hk, hc]
  simp

omit [Fintype A] [DecidableEq R] in
/-- For `p ≤ 1/2`, `p^{n_a}` is the smallest binomial probability. -/
lemma pow_deg_le_binomTerm {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 1 / 2) (z : R → Bool)
    (e : A → R → Bool) (a : A) : p ^ deg e a ≤ binomTerm p z e a := by
  have hadd := treatedDeg_add_controlDeg e z a
  have h1 : p ^ controlDeg e z a ≤ (1 - p) ^ controlDeg e z a :=
    pow_le_pow_left₀ hp.le (by linarith) _
  have hC : (1 : ℝ) ≤ ((deg e a).choose (treatedDeg e z a) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hkpos : 0 < p ^ treatedDeg e z a := pow_pos hp _
  have hmpos : 0 < (1 - p) ^ controlDeg e z a := pow_pos (by linarith) _
  unfold binomTerm
  calc p ^ deg e a = p ^ treatedDeg e z a * p ^ controlDeg e z a := by rw [← pow_add, hadd]
    _ ≤ p ^ treatedDeg e z a * (1 - p) ^ controlDeg e z a :=
        mul_le_mul_of_nonneg_left h1 hkpos.le
    _ = 1 * (p ^ treatedDeg e z a * (1 - p) ^ controlDeg e z a) := (one_mul _).symm
    _ ≤ ((deg e a).choose (treatedDeg e z a) : ℝ)
          * (p ^ treatedDeg e z a * (1 - p) ^ controlDeg e z a) :=
        mul_le_mul_of_nonneg_right hC (mul_pos hkpos hmpos).le
    _ = _ := by ring

omit [Fintype A] [DecidableEq R] in
/-- For `p ≤ 1/2`, the binomial probability is strictly larger than `p^{n_a}` when `a` has both a
treated and an untreated neighbour. -/
lemma pow_deg_lt_binomTerm {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 1 / 2) {z : R → Bool}
    {e : A → R → Bool} {a : A} (hk : 0 < treatedDeg e z a) (hm : 0 < controlDeg e z a) :
    p ^ deg e a < binomTerm p z e a := by
  have hadd := treatedDeg_add_controlDeg e z a
  have h1 : p ^ controlDeg e z a ≤ (1 - p) ^ controlDeg e z a :=
    pow_le_pow_left₀ hp.le (by linarith) _
  have hC : (1 : ℝ) < ((deg e a).choose (treatedDeg e z a) : ℝ) := by
    have h2 : 0 < (deg e a).choose (treatedDeg e z a) := Nat.choose_pos (by omega)
    have h3 : (deg e a).choose (treatedDeg e z a) ≠ 1 := by
      rw [Ne, Nat.choose_eq_one_iff]
      omega
    exact_mod_cast (by omega : 1 < (deg e a).choose (treatedDeg e z a))
  have hkpos : 0 < p ^ treatedDeg e z a := pow_pos hp _
  have hmpos : 0 < (1 - p) ^ controlDeg e z a := pow_pos (by linarith) _
  unfold binomTerm
  calc p ^ deg e a = p ^ treatedDeg e z a * p ^ controlDeg e z a := by rw [← pow_add, hadd]
    _ ≤ p ^ treatedDeg e z a * (1 - p) ^ controlDeg e z a :=
        mul_le_mul_of_nonneg_left h1 hkpos.le
    _ = 1 * (p ^ treatedDeg e z a * (1 - p) ^ controlDeg e z a) := (one_mul _).symm
    _ < ((deg e a).choose (treatedDeg e z a) : ℝ)
          * (p ^ treatedDeg e z a * (1 - p) ^ controlDeg e z a) :=
        mul_lt_mul_of_pos_right hC (mul_pos hkpos hmpos)
    _ = _ := by ring

omit [DecidableEq R] in
/-- If [every realized edge goes to a treated unit](hyp:h) and [`0 < p ≤ 1/2`](hyp:hp,hp2),
[the observed `W` is the minimum of its null support](goal). -/
theorem binomLL_le_of_all_treated {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 1 / 2) {z : R → Bool}
    {e : A → R → Bool} (h : ∀ a r, e a r = true → z r = true) (z' : R → Bool) :
    binomLL p z e ≤ binomLL p z' e := by
  unfold binomLL
  refine Finset.sum_le_sum fun a _ => ?_
  rw [binomTerm_of_all_treated p (h a)]
  exact Real.log_le_log (pow_pos hp _) (pow_deg_le_binomTerm hp hp2 z' e a)

/-! ### The printed test: valid, and powerless in the paper's example -/

omit [Fintype A] in
/-- **§3's printed test is valid.** If [`H₀`: the edges do not depend on the
treatment](hyp:hE), then for [any design](hyp:D), [any statistic `W(T, E(T))`](hyp:Wst) and [any
`α ≥ 0`](hyp:hα), [rejecting when `W` is strictly larger than the upper `α` quantile of
`T' ↦ W(T', E(T))` has probability at most `α`](goal). -/
theorem exog_upper_rule_valid (D : FiniteDesign (R → Bool)) (E : A → R → (R → Bool) → Bool)
    (e : A → R → Bool) (hE : ∀ a r z, E a r z = e a r)
    (Wst : (R → Bool) → (A → R → Bool) → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    (by classical exact D.Pr (fun z =>
      upperQuantile D (fun z' => Wst z' (fun a r => E a r z)) α < Wst z (fun a r => E a r z)))
      ≤ α := by
  classical
  have hEe : ∀ z, (fun a r => E a r z) = e := fun z => by funext a r; exact hE a r z
  simp only [hEe]
  exact upperQuantile_strict_valid D (fun z => Wst z e) hα

/-- **§3's power claim fails.** In the paper's example [edges form if and only if the
randomization unit is treated, which is `r`-driven and violates `H₀`](goal). With Bernoulli(`p`)
treatments, [`0 < p ≤ 1/2`](hyp:hp,hp2), and [any `0 ≤ α < 1`](hyp:hα,hα1), [the printed test
(reject if `W` is larger than the upper `α` quantile of its null law given the observed graph)
rejects at no assignment, so its power is `0`](goal), whatever the numbers of units. -/
theorem exog_upper_rule_power_zero [Nonempty A] [Nonempty R] {p : ℝ} (hp : 0 < p)
    (hp2 : p ≤ 1 / 2) {α : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) :
    let D := bern (R := R) p hp.le (by linarith)
    let E : A → R → (R → Bool) → Bool := fun _ r z => z r
    RDriven E ∧ (¬ ∃ e : A → R → Bool, ∀ a r z, E a r z = e a r)
      ∧ (∀ z, ¬ upperQuantile D (fun z' => binomLL p z' (fun a r => E a r z)) α
          < binomLL p z (fun a r => E a r z))
      ∧ (by classical exact D.Pr (fun z =>
          upperQuantile D (fun z' => binomLL p z' (fun a r => E a r z)) α
            < binomLL p z (fun a r => E a r z))) = (0 : ℝ) := by
  classical
  intro D E
  have hno : ∀ z, ¬ upperQuantile D (fun z' => binomLL p z' (fun a r => E a r z)) α
      < binomLL p z (fun a r => E a r z) := fun z =>
    not_upperQuantile_lt_of_forall_le D (fun z' => binomLL p z' (fun a r => E a r z)) hα hα1
      (binomLL_le_of_all_treated hp hp2 (fun _ _ h => h))
  refine ⟨fun _ _ _ _ h => h, ?_, hno, ?_⟩
  · rintro ⟨e, he⟩
    obtain ⟨a⟩ := ‹Nonempty A›
    obtain ⟨r⟩ := ‹Nonempty R›
    have h1 := he a r (fun _ => true)
    have h0 := he a r (fun _ => false)
    rw [← h0] at h1
    exact Bool.noConfusion h1
  · unfold FiniteDesign.Pr
    rw [D.E_congr (Y := fun _ => 0) fun z => ?_, D.E_const]
    simp only [FiniteDesign.ind, ite_eq_right (hno z)]

/-! ### The repair: look at both tails -/

omit [Fintype A] in
/-- **The two-sided test is valid.** If [`H₀`: the edges do not depend on the
treatment](hyp:hE), [the two-sided randomization test that resamples `T` against the observed
graph has level `α`](goal), for [any design](hyp:D) and [any statistic](hyp:Wst). -/
theorem exog_two_sided_valid (D : FiniteDesign (R → Bool)) (E : A → R → (R → Bool) → Bool)
    (e : A → R → Bool) (hE : ∀ a r z, E a r z = e a r)
    (Wst : (R → Bool) → (A → R → Bool) → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    (by classical exact D.Pr (fun z =>
      pvalTwo D (fun z' => Wst z' (fun a r => E a r z)) z ≤ α)) ≤ α := by
  classical
  have hEe : ∀ z, (fun a r => E a r z) = e := fun z => by funext a r; exact hE a r z
  simp only [hEe]
  exact pvalTwo_valid D (fun z => Wst z e) hα

/-- Product expectation over a block of coordinates under Bernoulli(`p`). -/
lemma bern_E_prod {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (g : Bool → ℝ) (B : Finset R) :
    (bern p h0 h1).E (fun z => ∏ r ∈ B, g (z r)) = (p * g true + (1 - p) * g false) ^ B.card := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert r B hr ih =>
    rw [Finset.card_insert_of_notMem hr, pow_succ', ← ih,
      (bern p h0 h1).E_congr (fun z => Finset.prod_insert hr),
      bern_E_block h0 h1 {r} (fun z => g (z r)) (fun z => ∏ i ∈ B, g (z i))
        (fun z z' h => by rw [h r (Finset.mem_singleton_self r)])
        (fun z z' h => Finset.prod_congr rfl fun i hi => by
          rw [h i (fun hi' => hr (Finset.mem_singleton.1 hi' ▸ hi))])]
    congr 1
    exact bernoulliDesign_E_treatInd (fun _ : R => p) (fun _ => h0) (fun _ => h1) r g

/-- The probability that a block is all treated or all untreated is at most
`p^|B| + (1 − p)^|B|`. -/
lemma bern_Pr_block_const_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (B : Finset R) :
    (by classical exact FiniteDesign.Pr (bern p h0 h1) (fun z =>
      (∀ r ∈ B, z r = true) ∨ (∀ r ∈ B, z r = false)))
      ≤ p ^ B.card + (1 - p) ^ B.card := by
  classical
  have ht := bern_E_prod h0 h1 (fun b => if b = true then (1 : ℝ) else 0) B
  have hf := bern_E_prod h0 h1 (fun b => if b = false then (1 : ℝ) else 0) B
  simp only [ite_true, mul_one, Bool.false_eq_true, ite_false, mul_zero, add_zero, zero_add,
    Bool.true_eq_false] at ht hf
  refine (FiniteDesign.Pr_or_le _ _ _).trans (le_of_eq ?_)
  rw [← ht, ← hf]
  unfold FiniteDesign.Pr
  congr 1 <;> refine FiniteDesign.E_congr _ fun z => ?_ <;>
    rw [Finset.prod_ite_zero] <;> simp [FiniteDesign.ind]

/-- **The two-sided test has power in the paper's example.** When [edges form if and only if the
randomization unit is treated](goal), with [`0 < p ≤ 1/2`](hyp:hp,hp2), [the lower-tail p-value of
`W` at `z` is at most `p^d + (1 − p)^d`, where `d` is the number of treated units, so the two-sided
test rejects at every `z` with `2(p^d + (1 − p)^d) ≤ α`](goal). -/
theorem exog_two_sided_power [Nonempty A] {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 1 / 2)
    (z : R → Bool) :
    let D := bern (R := R) p hp.le (by linarith)
    let W : (R → Bool) → ℝ := fun z' => binomLL p z' (fun (_ : A) r => z r)
    let d := (univ.filter fun r => z r = true).card
    pval D (fun z' => -W z') z ≤ p ^ d + (1 - p) ^ d
      ∧ ∀ α, 2 * (p ^ d + (1 - p) ^ d) ≤ α → pvalTwo D W z ≤ α := by
  classical
  intro D W d
  have hlow : pval D (fun z' => -W z') z ≤ p ^ d + (1 - p) ^ d := by
    refine le_trans ?_ (bern_Pr_block_const_le hp.le (by linarith)
      (univ.filter fun r => z r = true))
    unfold pval
    refine D.Pr_mono _ _ fun z' hz' => ?_
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨h1, h2⟩ := hcon
    push Not at h1 h2
    obtain ⟨r₁, hr₁, hr₁'⟩ := h1
    obtain ⟨r₂, hr₂, hr₂'⟩ := h2
    have hz₁ : z r₁ = true := (Finset.mem_filter.1 hr₁).2
    have hz₂ : z r₂ = true := (Finset.mem_filter.1 hr₂).2
    have hlt : W z < W z' := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ => ?_
      rw [binomTerm_of_all_treated (z := z) (e := fun _ r => z r) (a := a) p (fun _ h => h)]
      refine Real.log_lt_log (pow_pos hp _) (pow_deg_lt_binomTerm hp hp2 ?_ ?_)
      · refine Finset.card_pos.2 ⟨r₂, Finset.mem_filter.2 ⟨Finset.mem_univ _, hz₂, ?_⟩⟩
        simpa using hr₂'
      · refine Finset.card_pos.2 ⟨r₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, hz₁, ?_⟩⟩
        simpa using hr₁'
    linarith
  refine ⟨hlow, fun α hα => ?_⟩
  unfold pvalTwo
  have := min_le_right (pval D W z) (pval D (fun z' => -W z') z)
  linarith

end WangBakhitovCoey
end ExperimentLib
