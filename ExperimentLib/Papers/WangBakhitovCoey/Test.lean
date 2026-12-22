/-
Wang, Bakhitov & Coey (arXiv:2410.09267v2), §4.4: the randomization test of the sharp null
`β_a = 0 for all a` (Theorem 3), and §3's exogeneity test.

* `pval_valid`: for any finite design and any statistic `S`, the randomization p-value
  `p(ω) = Pr_{ω'}[S(ω') ≥ S(ω)]` satisfies `Pr[p ≤ α] ≤ α` for every `α ≥ 0`.
* `pval_test_valid` (**Theorem 3, validity, corrected rule**): under the sharp null the observed
  `μ̃^{u,c}` is the statistic computed from the imputed outcomes `y_a = α_a`, so rejecting when
  the randomization p-value of `|μ̃|` is at most `α` is a level-`α` test.
* `upperQuantile_rule_not_level` (**Theorem 3 as printed**): "reject if `|μ̃| ≥ c_α`" with `c_α`
  the upper `α` quantile of the null law is not level `α`. With one analysis unit and one
  randomization unit `|μ̃| ≡ 2`, so `c_α = 2` and the test rejects with probability `1`.
* `muTilde_null`, `E_muTilde_null`, `var_muTilde_null` (the null law, and the display after
  Theorem 3): under the null, `μ̃ = ∑_r (T_r − p) b_r`, `E μ̃ = 0`, and
  `Var(μ̃) = (p(1 − p))⁻¹ ∑_r (∑_a y_a C_a u_ar/(n_a U_a))²`.
* `exog_test_valid` (§3, "Detecting general departures from edge exogeneity"): under `H₀`
  (`E(T)` does not depend on `T`), the conditional randomization test that resamples `T` against
  the observed graph is level `α`. The printed rejection region and its power are in
  `ExogeneityTest.lean`.
-/
module

public import ExperimentLib.Papers.WangBakhitovCoey.Unbiased
public import Causalean.Experimentation.DesignBased.EdgeVarianceBound
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace WangBakhitovCoey

open Bipartite (ind ind_true ind_false)

/-! ### Randomization p-values -/

section PValue

variable {Ω : Type*} [Fintype Ω]

/-- The [randomization p-value](goal) of [the statistic `S`](hyp:S) at [the realized
assignment `ω`](hyp:ω): the null probability that `S` is at least its realized value. -/
noncomputable def pval (D : FiniteDesign Ω) (S : Ω → ℝ) (ω : Ω) : ℝ := by
  classical exact D.Pr (fun ω' => S ω ≤ S ω')

/-- **Randomization tests are valid.** For [any finite design](hyp:D), [any statistic](hyp:S) and
[any level `α ≥ 0`](hyp:hα), [`Pr[p(ω) ≤ α] ≤ α`](goal). -/
theorem pval_valid (D : FiniteDesign Ω) (S : Ω → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    (by classical exact D.Pr (fun ω => pval D S ω ≤ α)) ≤ α := by
  classical
  set T := univ.filter fun ω => pval D S ω ≤ α
  rcases T.eq_empty_or_nonempty with hT | hT
  · have : D.Pr (fun ω => pval D S ω ≤ α) = 0 := by
      unfold FiniteDesign.Pr
      rw [D.E_congr (Y := fun _ => 0) fun ω => ?_, D.E_const]
      unfold FiniteDesign.ind
      have : ω ∉ T := by rw [hT]; exact Finset.notMem_empty ω
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at this
      simp [this]
    simpa [this] using hα
  · obtain ⟨ω₀, hω₀, hmin⟩ := T.exists_min_image S hT
    have hω₀' : pval D S ω₀ ≤ α := (Finset.mem_filter.1 hω₀).2
    refine le_trans ?_ hω₀'
    unfold pval
    exact D.Pr_mono _ _ fun ω hω => hmin ω (Finset.mem_filter.2 ⟨Finset.mem_univ _, hω⟩)

end PValue

/-! ### The test statistic -/

variable {A R : Type*} [Fintype A] [Fintype R] [DecidableEq R]

/-- `C_a = ∑_r w_ar c_ar`. -/
def Cw (w c : A → R → ℝ) (a : A) : ℝ := ∑ r, w a r * c a r

/-- The [test statistic](goal) `μ̃^{u,c} = n_a⁻¹ ∑_a β̂_a^u ∑_r w_ar c_ar` (eq. (5)). -/
noncomputable def muTilde (D : FiniteDesign (R → Bool)) (E : A → R → (R → Bool) → Bool)
    (w u c : A → R → ℝ) (Y : A → (R → Bool) → ℝ) (z : R → Bool) : ℝ :=
  (1 / (Fintype.card A : ℝ)) * ∑ a, betaHat D E w u Y a z * Cw w c a

/-- **Theorem 3, validity (corrected rule).** Under [the sharp null `β ≡ 0`](hyp:α), the observed
statistic [equals the statistic computed from the imputed outcomes `y_a = α_a`, whose law is
known](goal), and rejecting when the randomization p-value of `|μ̃|` is at most [a level
`α' ≥ 0`](hyp:hα) is [a level-`α'` test](goal). No assumption beyond the design is needed. -/
theorem pval_test_valid (D : FiniteDesign (R → Bool)) (E : A → R → (R → Bool) → Bool)
    (w u c : A → R → ℝ) (α : A → ℝ) {α' : ℝ} (hα : 0 ≤ α') :
    (∀ z, muTilde D E w u c (yLin E w α (fun _ => 0)) z = muTilde D E w u c (fun a _ => α a) z)
      ∧
      (by classical exact D.Pr (fun z => pval D (fun z' => |muTilde D E w u c (fun a _ => α a) z'|)
          z ≤ α')) ≤ α' := by
  refine ⟨fun z => ?_, pval_valid D _ hα⟩
  simp [muTilde, betaHat, yLin]

/-! ### The null law and its variance -/

/-- Under [the sharp null](hyp:α), Bernoulli(`p`), [`r`-driven edges](hyp:hRD) and [`u` on an
anchor graph](hyp:hu,hG), [`μ̃ = ∑_r (T_r − p) b_r`](goal) with
`b_r = n_a⁻¹ ∑_a α_a C_a u_ar/(p(1 − p) U_a)`. -/
theorem muTilde_null {E : A → R → (R → Bool) → Bool} (hRD : RDriven E) {G : A → R → Bool}
    (hG : AnchorAtOne E G) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (w u c : A → R → ℝ)
    (hu : ∀ a r, u a r ≠ 0 → G a r = true) (α : A → ℝ) (z : R → Bool) :
    muTilde (bern p hp.le hp1.le) E w u c (fun a _ => α a) z
      = ∑ r, (ind (z r) - p) * ((1 / (Fintype.card A : ℝ)) * ∑ a,
          α a * Cw w c a * u a r / (p * (1 - p) * ∑ r', w a r' * u a r')) := by
  unfold muTilde betaHat
  have hEz : ∀ a, (bern p hp.le hp1.le).E (zU u a) = ∑ r, u a r * p := by
    intro a
    unfold zU
    rw [FiniteDesign.E_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [FiniteDesign.E_const_mul, bern_E_ind]
  simp only [hEz, cov_x_zU_anchor hRD hG hp.le hp1.le w u hu, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold zU
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

/-- Under the hypotheses of `muTilde_null`, [`E(μ̃ | y, H₀) = 0`](goal). -/
theorem E_muTilde_null {E : A → R → (R → Bool) → Bool} (hRD : RDriven E) {G : A → R → Bool}
    (hG : AnchorAtOne E G) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (w u c : A → R → ℝ)
    (hu : ∀ a r, u a r ≠ 0 → G a r = true) (α : A → ℝ) :
    (bern p hp.le hp1.le).E (muTilde (bern p hp.le hp1.le) E w u c (fun a _ => α a)) = 0 := by
  rw [FiniteDesign.E_congr _ (muTilde_null hRD hG hp hp1 w u c hu α), FiniteDesign.E_sum]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [FiniteDesign.E_mul_const, FiniteDesign.E_sub, bern_E_ind, FiniteDesign.E_const, sub_self,
    zero_mul]

/-- **The variance display after Theorem 3.** Under the hypotheses of `muTilde_null`,
[`Var(μ̃ | y, H₀) = (p(1 − p))⁻¹ ∑_r (∑_a y_a C_a u_ar/(n_a U_a))²`](goal). -/
theorem var_muTilde_null {E : A → R → (R → Bool) → Bool} (hRD : RDriven E) {G : A → R → Bool}
    (hG : AnchorAtOne E G) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (w u c : A → R → ℝ)
    (hu : ∀ a r, u a r ≠ 0 → G a r = true) (α : A → ℝ) :
    (bern p hp.le hp1.le).Var (muTilde (bern p hp.le hp1.le) E w u c (fun a _ => α a))
      = 1 / (p * (1 - p)) * ∑ r, (∑ a, α a * Cw w c a * u a r
          / ((Fintype.card A : ℝ) * ∑ r', w a r' * u a r')) ^ 2 := by
  set D := bern (R := R) p hp.le hp1.le
  set b : R → ℝ := fun r => (1 / (Fintype.card A : ℝ)) * ∑ a,
    α a * Cw w c a * u a r / (p * (1 - p) * ∑ r', w a r' * u a r')
  have hpt : ∀ z, muTilde D E w u c (fun a _ => α a) z
      = (∑ r, b r * ind (z r)) - ∑ r, b r * p := by
    intro z
    rw [muTilde_null hRD hG hp hp1 w u c hu α z, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  have hV : D.Var (muTilde D E w u c (fun a _ => α a))
      = D.Cov (fun z => ∑ r, b r * ind (z r))
          (fun z => ∑ r, b r * ind (z r)) := by
    rw [D.Var_congr hpt, D.Cov_self]
    unfold FiniteDesign.Var
    rw [D.E_sub, D.E_const]
    exact D.E_congr fun z => by ring
  have h1 := cov_sum_mul_ind_eq D p (bern_E_ind hp.le hp1.le)
    (fun r r' h => bern_Cov_ind hp.le hp1.le h) (fun r _ => b r) (fun r _ => b r)
  rw [hV, h1]
  have hp' : p * (1 - p) ≠ 0 := mul_ne_zero hp.ne' (sub_ne_zero.2 hp1.ne')
  have hb : ∀ r, b r = (1 / (p * (1 - p))) * ∑ a, α a * Cw w c a * u a r
      / ((Fintype.card A : ℝ) * ∑ r', w a r' * u a r') := by
    intro r
    simp only [b]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hb r]
  field_simp

/-! ### The printed rejection rule -/

/-- The [upper `α` quantile](goal) of [a statistic `S`](hyp:S) under [a design](hyp:D):
the least `c` with `Pr[S > c] ≤ α`. -/
noncomputable def upperQuantile {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (S : Ω → ℝ)
    (α : ℝ) : ℝ := by
  classical exact sInf {c : ℝ | D.Pr (fun ω => c < S ω) ≤ α}

namespace Thm3CE

/-- One analysis unit, one randomization unit, the edge always present. -/
def E : Unit → Unit → (Unit → Bool) → Bool := fun _ _ _ => true
/-- The anchor subgraph: the single edge. -/
def G : Unit → Unit → Bool := fun _ _ => true
/-- The edge weight `1`. -/
def w : Unit → Unit → ℝ := fun _ _ => 1

/-- The null statistic is `|μ̃| ≡ 2`. -/
lemma abs_muTilde (z : Unit → Bool) :
    |muTilde (bern (1 / 2 : ℝ) (by norm_num) (by norm_num)) E w w (cAnchor G)
      (fun _ _ => (1 : ℝ)) z| = 2 := by
  rw [muTilde_null (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (by norm_num) (by norm_num) w w
    (cAnchor G) (fun _ _ _ => rfl)]
  simp only [Fintype.univ_unit, Finset.sum_singleton, Cw, cAnchor, G, w, ind_true]
  cases z () <;> norm_num

/-- **Theorem 3's printed rule is not level `α`.** Under the sharp null (`y ≡ 1`, `β ≡ 0`), with
one analysis unit and one randomization unit, Bernoulli(1/2), `u = w = c = 1` (an instance of
the hypotheses of Theorems 1 and 2, by inspection), [for every
`α ∈ [0, 1)` the upper `α` quantile of `|μ̃|` is `2` and "reject if `|μ̃| ≥ c_α`" rejects with
probability `1`](goal). -/
theorem upperQuantile_rule_not_level {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    let D := bern (R := Unit) (1 / 2 : ℝ) (by norm_num) (by norm_num)
    let S := fun z => |muTilde D E w w (cAnchor G) (fun _ _ => (1 : ℝ)) z|
    upperQuantile D S α = 2 ∧ (by classical exact D.Pr (fun z => upperQuantile D S α ≤ S z))
      = (1 : ℝ) := by
  classical
  intro D S
  have hS : ∀ z, S z = 2 := abs_muTilde
  have hq : upperQuantile D S α = 2 := by
    unfold upperQuantile
    have hset : {c : ℝ | D.Pr (fun ω => c < S ω) ≤ α} = Set.Ici 2 := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_Ici, hS]
      by_cases hc : c < 2
      · have : D.Pr (fun _ => c < (2 : ℝ)) = 1 := by
          unfold FiniteDesign.Pr FiniteDesign.ind; simp [hc]
        rw [this]; constructor
        · intro h; linarith
        · intro h; linarith
      · have : D.Pr (fun _ => c < (2 : ℝ)) = 0 := by
          unfold FiniteDesign.Pr FiniteDesign.ind; simp [hc]
        rw [this]; constructor
        · intro _; linarith
        · intro _; exact hα0
    convert csInf_Ici
  refine ⟨hq, ?_⟩
  rw [hq]
  unfold FiniteDesign.Pr FiniteDesign.ind
  simp [hS]

end Thm3CE

/-! ### The exogeneity test (§3) -/

omit [Fintype A] in
/-- **§3's exogeneity test is valid.** If [`H₀`: the edges do not depend on the treatment](hyp:hE),
any statistic `W(T, E(T))` of the assignment and the realized graph equals `W(T, e)` for the
fixed graph `e`, so [resampling `T` against the observed graph is a level-`α` test](goal) for
[any design](hyp:D) and [any statistic](hyp:Wst). -/
theorem exog_test_valid (D : FiniteDesign (R → Bool)) (E : A → R → (R → Bool) → Bool)
    (e : A → R → Bool) (hE : ∀ a r z, E a r z = e a r)
    (Wst : (R → Bool) → (A → R → Bool) → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    (∀ z, Wst z (fun a r => E a r z) = Wst z e)
      ∧ (by classical exact D.Pr (fun z => pval D (fun z' => Wst z' e) z ≤ α)) ≤ α := by
  refine ⟨fun z => ?_, pval_valid D _ hα⟩
  congr 1
  funext a r
  exact hE a r z

end WangBakhitovCoey
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.WangBakhitovCoey

@[deprecated (since := "2026-12-13")] alias theorem3_valid := pval_test_valid

end ExperimentLib.WangBakhitovCoey

namespace ExperimentLib.WangBakhitovCoey.Thm3CE

@[deprecated (since := "2026-12-13")]
alias theorem3_printed_rule_fails := upperQuantile_rule_not_level

end ExperimentLib.WangBakhitovCoey.Thm3CE
