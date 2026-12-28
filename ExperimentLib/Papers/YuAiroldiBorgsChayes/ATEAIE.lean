/-
Yu, Airoldi, Borgs & Chayes (arXiv:2205.12803v2), appendices B and C: unbiased individually
weighted linear estimators for the average treatment effect (ATE) and the average interference
effect (AIE).

Throughout, the network `E` is assumed irreflexive (`∀ i, ¬ E i i`): `ate_eq` contains `γ_{ii}`
and `aie_eq` excludes it, so a self-edge would change which coefficient the estimand puts on it.
The paper's networks have no self-edges.

* `ate_LF`, `aie_LF`: both estimands as linear forms in the parameters.
* `UnbiasedATE`, `UnbiasedATEAdj`, `UnbiasedAIE`, `UnbiasedAIEAdj`: unbiasedness of `est(w, v)`
  and `est_{−α}(w, v)` over the model class `Params.Supp E`; `unbiasedATE_iff_coef`,
  `unbiasedATEAdj_iff_coef`, `unbiasedAIE_iff_coef`, `unbiasedAIEAdj_iff_coef` are the coefficient
  equations of the paper's proofs.
* `thm_ATE` (thm:ATE), as an iff: unbiased iff the weights are Horvitz–Thompson with
  `0 < E z_i < 1` and `E[z_i z_k] = E z_i E z_k` on every edge (the paper's "`z_k ⊥ z_i`"; for
  binary variables uncorrelated and independent coincide).
* `cor_ATE` (cor:ATE): pairwise uncorrelated treatments make HT unbiased for ATE with fully dense
  interference (`E k i ↔ k ≠ i`); `cor_ATE_bernoulli` instantiates it with Causalean's Bernoulli
  design.
* `thm_ATE_2` (thm:ATE_2): with `E[z_i z_k] = ρ_i E z_k` on every edge (the paper's
  `P(z_i = 1 | z_k = 1) = ρ_i`, multiplied out), `ρ_i ≠ 1` and `E z_i > 0` (both implicit in the
  paper), the estimator with `w_i = 1/(n E z_i)`, `v_i = −ρ_i/(n E z_i (1 − ρ_i))` is unbiased.
  `thm_ATE_2_crd`: under complete randomization of `m` units, `0 < m < n`, `ρ_i = (m − 1)/(n − 1)`.
* `thm_AIE` (thm:AIE), for any network with an edge. The degenerate empty network is excluded: there
  `AIE = 0` and `w = v = 0` is unbiased (`thm_AIE_empty`). `thm_AIE_unknown` is the paper's reading,
  an unknown network, where no edge has to be assumed. The proof covers `E z_i ∈ {0, 1}`, which the
  paper's "the first two constraints force `w_i = v_i = 0`" skips: there the `γ` coefficient
  vanishes for other reasons.
* `thm_AIE_2` (thm:AIE_2): with `E[(1 − z_i) z_k] = ρ_i (1 − E z_i)` on every edge (the paper's
  `P(z_k = 1 | z_i = 0) = ρ_i`, multiplied out), `ρ_i ≠ 0` and `E z_i < 1` (implicit in the
  paper), `w = 0`, `v_i = 1/(n ρ_i E[1 − z_i])` is unbiased. `thm_AIE_2_crd`: under complete
  randomization, `ρ_i = m/(n − 1)`.
-/
module

public import ExperimentLib.Papers.YuAiroldiBorgsChayes.Unbiased
public import Causalean.Experimentation.DesignBased.Designs.Bernoulli
public import Mathlib.Tactic.Positivity

@[expose] public section

open scoped BigOperators
open Finset Causalean.Experimentation.DesignBased

set_option linter.unusedSectionVars false

namespace YuAiroldiBorgsChayes

variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### The estimands as linear forms -/

lemma ate_LF (θ : Params U) :
    ate θ = LF 0 (fun _ => 1 / nU U) (fun k i => if k = i then 1 / nU U else 0) θ := by
  rw [ate_eq, LF]
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, zero_add, ite_mul,
    Finset.sum_ite_eq, mem_univ, ↓reduceIte]
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

lemma aie_LF (θ : Params U) :
    aie θ = LF 0 0 (fun k i => if k = i then 0 else 1 / nU U) θ := by
  rw [aie_eq, LF]
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, zero_add]
  conv_rhs => rw [Finset.sum_comm]
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, ← sum_erase_add _ _ (mem_univ i)]
  simp only [↓reduceIte, zero_mul, add_zero]
  exact sum_congr rfl fun k hk => by simp [ne_of_mem_erase hk]

omit [Fintype U] [DecidableEq U] in
lemma forall_edge_congr {E : U → U → Prop} {f g g' : U → U → ℝ}
    (h : ∀ k i, E k i → g k i = g' k i) :
    (∀ k i, E k i → f k i = g k i) ↔ (∀ k i, E k i → f k i = g' k i) :=
  ⟨fun H k i e => (H k i e).trans (h k i e), fun H k i e => (H k i e).trans (h k i e).symm⟩

omit [Fintype U] [DecidableEq U] in
lemma ne_of_irrefl {E : U → U → Prop} (hirr : ∀ i, ¬ E i i) {k i : U} (h : E k i) : k ≠ i := by
  rintro rfl; exact hirr k h

section Moments

variable (D : FiniteDesign (U → Bool))

/-- With the Horvitz–Thompson weights the `γ_{ki}` coefficient is
`(E[z_i z_k] − E z_i E z_k)/(n E z_i (1 − E z_i))`. -/
lemma gcoef_HT {i : U} (k : U) (hp0 : 0 < pr D i) (hp1 : pr D i < 1) :
    gcoef D (fun i => 1 / (nU U * pr D i)) (fun i => -1 / (nU U * (1 - pr D i))) k i =
      (mm D i k - pr D i * pr D k) / (nU U * pr D i * (1 - pr D i)) := by
  have hn := (nU_pos i).ne'
  have h0 := hp0.ne'
  have h1 : 1 - pr D i ≠ 0 := by linarith
  unfold gcoef
  field_simp
  ring

end Moments

/-! ### Average treatment effect (appendix B) -/

section ATE

variable (D : FiniteDesign (U → Bool)) (E : U → U → Prop)

/-- `est(w, v)` is [unbiased for the ATE](goal) under [design `D`](hyp:D) for [every parameter
supported on `E`](hyp:E). -/
def UnbiasedATE (w v : U → ℝ) : Prop :=
  ∀ θ : Params U, θ.Supp E → D.E (linEst w v θ) = ate θ

/-- `est_{−α}(w, v)` is [unbiased for the ATE](goal) under [design `D`](hyp:D) for [every
parameter supported on `E`](hyp:E). -/
def UnbiasedATEAdj (w v : U → ℝ) : Prop :=
  ∀ θ : Params U, θ.Supp E → D.E (adjEst w v θ) = ate θ

/-- The coefficient equations of the proof of thm:ATE, for [an irreflexive network](hyp:hirr):
[unbiasedness](goal) iff `w_i E z_i + v_i E[1 − z_i] = 0`, `w_i E z_i = 1/n`, and the `γ_{ki}`
coefficient is `0` on every edge. -/
theorem unbiasedATE_iff_coef (hirr : ∀ i, ¬ E i i) (w v : U → ℝ) :
    UnbiasedATE D E w v ↔
      (∀ i, w i * pr D i + v i * (1 - pr D i) = 0) ∧ (∀ i, w i * pr D i = 1 / nU U) ∧
        (∀ k i, E k i → gcoef D w v k i = 0) := by
  have : UnbiasedATE D E w v ↔ ∀ θ : Params U, θ.Supp E →
      LF (fun i => w i * pr D i + v i * (1 - pr D i)) (fun i => w i * pr D i) (gcoef D w v) θ =
        LF 0 (fun _ => 1 / nU U) (fun k i => if k = i then 1 / nU U else 0) θ := by
    unfold UnbiasedATE; simp only [E_linEst_LF, ate_LF]
  rw [this, LF_eq_iff]
  exact and_congr Iff.rfl (and_congr Iff.rfl
    (forall_edge_congr fun k i h => by simp [ne_of_irrefl hirr h]))

/-- Coefficient equations for `est_{−α}` and the ATE (proof of thm:ATE_2), for [an irreflexive
network](hyp:hirr): [unbiasedness](goal) iff `w_i E z_i = 1/n` and the `γ_{ki}` coefficient is
`0` on every edge. -/
theorem unbiasedATEAdj_iff_coef (hirr : ∀ i, ¬ E i i) (w v : U → ℝ) :
    UnbiasedATEAdj D E w v ↔
      (∀ i, w i * pr D i = 1 / nU U) ∧ (∀ k i, E k i → gcoef D w v k i = 0) := by
  have : UnbiasedATEAdj D E w v ↔ ∀ θ : Params U, θ.Supp E →
      LF 0 (fun i => w i * pr D i) (gcoef D w v) θ =
        LF 0 (fun _ => 1 / nU U) (fun k i => if k = i then 1 / nU U else 0) θ := by
    unfold UnbiasedATEAdj; simp only [E_adjEst_LF, ate_LF]
  rw [this, LF_eq_iff]
  exact (and_iff_right fun _ => rfl).trans (and_congr Iff.rfl
    (forall_edge_congr fun k i h => by simp [ne_of_irrefl hirr h]))

/-- **thm:ATE**, as an iff. For [an irreflexive network](hyp:hirr), [`est(w, v)` is unbiased
for the ATE](goal) iff `0 < E z_i < 1`, `w_i = 1/(n E z_i)`, `v_i = −1/(n E[1 − z_i])` for every
unit, and `E[z_i z_k] = E z_i E z_k` on every edge. -/
theorem thm_ATE (hirr : ∀ i, ¬ E i i) (w v : U → ℝ) :
    UnbiasedATE D E w v ↔
      (∀ i, 0 < pr D i ∧ pr D i < 1 ∧ w i = 1 / (nU U * pr D i) ∧
          v i = -1 / (nU U * (1 - pr D i))) ∧
        (∀ k i, E k i → mm D i k = pr D i * pr D k) := by
  rw [unbiasedATE_iff_coef D E hirr]
  constructor
  · rintro ⟨hα, hβ, hγ⟩
    have hw := fun i => weights_of_coef D (hα i) (hβ i)
    refine ⟨hw, fun k i hE => ?_⟩
    obtain ⟨hp0, hp1, hwi, hvi⟩ := hw i
    have h := hγ k i hE
    have hv : v = fun i => -1 / (nU U * (1 - pr D i)) := funext fun j => (hw j).2.2.2
    have hw' : w = fun i => 1 / (nU U * pr D i) := funext fun j => (hw j).2.2.1
    rw [hv, hw', gcoef_HT D k hp0 hp1, div_eq_zero_iff] at h
    rcases h with h | h
    · linarith
    · exfalso
      have hn := nU_pos i
      have : 0 < nU U * pr D i * (1 - pr D i) := by
        have : 0 < 1 - pr D i := by linarith
        positivity
      linarith
  · rintro ⟨hw, hE⟩
    have hv : v = fun i => -1 / (nU U * (1 - pr D i)) := funext fun j => (hw j).2.2.2
    have hw' : w = fun i => 1 / (nU U * pr D i) := funext fun j => (hw j).2.2.1
    subst hv hw'
    refine ⟨fun i => (coef_of_weights D (hw i).1 (hw i).2.1).1,
      fun i => (coef_of_weights D (hw i).1 (hw i).2.1).2, fun k i he => ?_⟩
    rw [gcoef_HT D k (hw i).1 (hw i).2.1, hE k i he, sub_self, zero_div]

/-- **cor:ATE.** If [`0 < E z_i < 1`](hyp:hp) and [distinct units' treatments are
uncorrelated](hyp:hind), [the Horvitz–Thompson estimator is unbiased for the ATE](goal) even
when interference is fully dense (`E k i ↔ k ≠ i`). -/
theorem cor_ATE (hp : ∀ i, 0 < pr D i ∧ pr D i < 1)
    (hind : ∀ i k, i ≠ k → mm D i k = pr D i * pr D k) :
    UnbiasedATE D (fun k i => k ≠ i) (fun i => 1 / (nU U * pr D i))
      (fun i => -1 / (nU U * (1 - pr D i))) := by
  rw [thm_ATE D _ (fun i h => h rfl)]
  exact ⟨fun i => ⟨(hp i).1, (hp i).2, rfl, rfl⟩, fun k i h => hind i k (Ne.symm h)⟩

/-- **cor:ATE for Bernoulli randomization.** Under [independent Bernoulli(`q_i`) assignment with
`0 < q_i < 1`](hyp:hq), [the Horvitz–Thompson estimator is unbiased for the ATE](goal) with fully
dense interference. -/
theorem cor_ATE_bernoulli (q : U → ℝ) (hq : ∀ i, 0 < q i ∧ q i < 1) :
    UnbiasedATE (bernoulliDesign q (fun i => (hq i).1.le) (fun i => (hq i).2.le))
      (fun k i => k ≠ i) (fun i => 1 / (nU U * q i)) (fun i => -1 / (nU U * (1 - q i))) := by
  set D := bernoulliDesign q (fun i => (hq i).1.le) (fun i => (hq i).2.le)
  have hpr : ∀ i, pr D i = q i := fun i =>
    bernoulliDesign_E_treat q (fun i => (hq i).1.le) (fun i => (hq i).2.le) i
  have hmm : ∀ i k, i ≠ k → mm D i k = pr D i * pr D k := fun i k h => by
    rw [hpr, hpr]
    exact bernoulliDesign_E_treatInd_pair q (fun i => (hq i).1.le) (fun i => (hq i).2.le) h
  have h := cor_ATE D (fun i => by rw [hpr]; exact hq i) hmm
  simp only [hpr] at h
  exact h

/-- **thm:ATE_2.** For [an irreflexive network](hyp:hirr), if [`E z_i > 0`](hyp:hp), [`ρ_i ≠
1`](hyp:hρ) and [`E[z_i z_k] = ρ_i E z_k` on every edge](hyp:hcond), then [`(1/n) Σ (z_i/E z_i −
(1 − z_i) ρ_i/(E z_i (1 − ρ_i))) (Y_i − α_i)` is unbiased for the ATE](goal). -/
theorem thm_ATE_2 (ρ : U → ℝ) (hirr : ∀ i, ¬ E i i) (hp : ∀ i, 0 < pr D i)
    (hρ : ∀ i, ρ i ≠ 1) (hcond : ∀ k i, E k i → mm D i k = ρ i * pr D k) :
    UnbiasedATEAdj D E (fun i => 1 / (nU U * pr D i))
      (fun i => -ρ i / (nU U * pr D i * (1 - ρ i))) := by
  rw [unbiasedATEAdj_iff_coef D E hirr]
  refine ⟨fun i => ?_, fun k i hE => ?_⟩
  · have hn := (nU_pos i).ne'; have := (hp i).ne'; field_simp
  · have hn := (nU_pos i).ne'
    have h0 := (hp i).ne'
    have h1 : 1 - ρ i ≠ 0 := sub_ne_zero.mpr (Ne.symm (hρ i))
    unfold gcoef
    rw [hcond k i hE]
    field_simp
    ring

omit [DecidableEq U] in
/-- `2 ≤ n` as a real number when `0 < m < n`. -/
lemma two_le_nU {m : ℕ} (hm0 : 0 < m) (hmn : m < Fintype.card U) : (2 : ℝ) ≤ nU U := by
  unfold nU; exact_mod_cast (by omega : 2 ≤ Fintype.card U)

/-- **thm:ATE_2 under complete randomization.** Treating [`m` units](hyp:hm) with [`0 < m <
n`](hyp:hm0,hmn) satisfies the condition with `E z_i = m/n` and `ρ_i = (m − 1)/(n − 1)`, so [the
thm:ATE_2 estimator with these values is unbiased for the ATE](goal) on [any irreflexive
network](hyp:hirr). -/
theorem thm_ATE_2_crd (m : ℕ) (hm : m ≤ Fintype.card U) (hm0 : 0 < m)
    (hmn : m < Fintype.card U) (hirr : ∀ i, ¬ E i i) :
    UnbiasedATEAdj (crd m hm) E (fun _ => 1 / (nU U * ((m : ℝ) / nU U)))
      (fun _ => -(((m : ℝ) - 1) / (nU U - 1)) /
        (nU U * ((m : ℝ) / nU U) * (1 - ((m : ℝ) - 1) / (nU U - 1)))) := by
  have hn2 := two_le_nU hm0 hmn
  have hN1 : nU U - 1 ≠ 0 := by linarith
  have hN : nU U ≠ 0 := by linarith
  have hm0' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hpr : ∀ i, pr (crd m hm) i = (m : ℝ) / nU U := fun i => pr_crd m hm i
  have hρ : ((m : ℝ) - 1) / (nU U - 1) ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq hN1]
    intro h
    have : (m : ℝ) = (Fintype.card U : ℝ) := by unfold nU at h; linarith
    exact hmn.ne (by exact_mod_cast this)
  have h := thm_ATE_2 (crd m hm) E (fun _ => ((m : ℝ) - 1) / (nU U - 1)) hirr
    (fun i => by rw [hpr]; positivity) (fun _ => hρ) (fun k i hE => by
      have hik : i ≠ k := Ne.symm (ne_of_irrefl hirr hE)
      rw [hpr, show mm (crd m hm) i k = ((m : ℝ) * ((m : ℝ) - 1)) / (nU U * (nU U - 1)) from
        mm_crd m hm hik]
      field_simp)
  simp only [hpr] at h
  exact h

end ATE

/-! ### Average interference effect (appendix C) -/

section AIE

variable (D : FiniteDesign (U → Bool)) (E : U → U → Prop)

/-- `est(w, v)` is [unbiased for the AIE](goal) under [design `D`](hyp:D) for [every parameter
supported on `E`](hyp:E). -/
def UnbiasedAIE (w v : U → ℝ) : Prop :=
  ∀ θ : Params U, θ.Supp E → D.E (linEst w v θ) = aie θ

/-- `est_{−α}(w, v)` is [unbiased for the AIE](goal) under [design `D`](hyp:D) for [every
parameter supported on `E`](hyp:E). -/
def UnbiasedAIEAdj (w v : U → ℝ) : Prop :=
  ∀ θ : Params U, θ.Supp E → D.E (adjEst w v θ) = aie θ

/-- The coefficient equations of the proof of thm:AIE, for [an irreflexive network](hyp:hirr):
[unbiasedness](goal) iff `w_i E z_i + v_i E[1 − z_i] = 0`, `w_i E z_i = 0`, and the `γ_{ki}`
coefficient is `1/n` on every edge. -/
theorem unbiasedAIE_iff_coef (hirr : ∀ i, ¬ E i i) (w v : U → ℝ) :
    UnbiasedAIE D E w v ↔
      (∀ i, w i * pr D i + v i * (1 - pr D i) = 0) ∧ (∀ i, w i * pr D i = 0) ∧
        (∀ k i, E k i → gcoef D w v k i = 1 / nU U) := by
  have : UnbiasedAIE D E w v ↔ ∀ θ : Params U, θ.Supp E →
      LF (fun i => w i * pr D i + v i * (1 - pr D i)) (fun i => w i * pr D i) (gcoef D w v) θ =
        LF 0 0 (fun k i => if k = i then 0 else 1 / nU U) θ := by
    unfold UnbiasedAIE; simp only [E_linEst_LF, aie_LF]
  rw [this, LF_eq_iff]
  exact and_congr Iff.rfl (and_congr Iff.rfl
    (forall_edge_congr fun k i h => by simp [ne_of_irrefl hirr h]))

/-- Coefficient equations for `est_{−α}` and the AIE (proof of thm:AIE_2), for [an irreflexive
network](hyp:hirr): [unbiasedness](goal) iff `w_i E z_i = 0` and the `γ_{ki}` coefficient is
`1/n` on every edge. -/
theorem unbiasedAIEAdj_iff_coef (hirr : ∀ i, ¬ E i i) (w v : U → ℝ) :
    UnbiasedAIEAdj D E w v ↔
      (∀ i, w i * pr D i = 0) ∧ (∀ k i, E k i → gcoef D w v k i = 1 / nU U) := by
  have : UnbiasedAIEAdj D E w v ↔ ∀ θ : Params U, θ.Supp E →
      LF 0 (fun i => w i * pr D i) (gcoef D w v) θ =
        LF 0 0 (fun k i => if k = i then 0 else 1 / nU U) θ := by
    unfold UnbiasedAIEAdj; simp only [E_adjEst_LF, aie_LF]
  rw [this, LF_eq_iff]
  exact (and_iff_right fun _ => rfl).trans (and_congr Iff.rfl
    (forall_edge_congr fun k i h => by simp [ne_of_irrefl hirr h]))

/-- **thm:AIE**, for a network with [at least one edge](hyp:hedge) and [no
self-edges](hyp:hirr): [no individually weighted linear estimator is unbiased for the
AIE](goal). -/
theorem thm_AIE (hirr : ∀ i, ¬ E i i) (hedge : ∃ k i, E k i) (w v : U → ℝ) :
    ¬ UnbiasedAIE D E w v := by
  obtain ⟨k, i, hE⟩ := hedge
  rw [unbiasedAIE_iff_coef D E hirr]
  rintro ⟨hα, hβ, hγ⟩
  have g := hγ k i hE
  unfold gcoef at g
  have hn := one_div_pos.mpr (nU_pos i)
  have hw := hβ i
  have hv : v i * (1 - pr D i) = 0 := by linarith [hα i]
  have hzero : w i * mm D i k + v i * (pr D k - mm D i k) = 0 := by
    rcases mul_eq_zero.mp hw with hw0 | hp0
    · rcases mul_eq_zero.mp hv with hv0 | hp1
      · rw [hw0, hv0]; ring
      · have h1 := pr_sub_mm_le D i k
        have h2 := mm_le_pr_right D i k
        have : pr D k - mm D i k = 0 := by linarith
        rw [hw0, this]; ring
    · have h1 := mm_le_pr_left D i k
      have h2 := mm_nonneg D i k
      have hm : mm D i k = 0 := by linarith
      have hv0 : v i = 0 := by rw [hp0, sub_zero, mul_one] at hv; exact hv
      rw [hm, hv0]; ring
  linarith

/-- **thm:AIE for an unknown network.** With [at least two units](hyp:U), [no estimator `est(w, v)`
is unbiased for the AIE over every parameter vector without self-effects](goal): the network is not
restricted, so no edge has to be assumed. -/
theorem thm_AIE_unknown [Nontrivial U] (w v : U → ℝ) :
    ¬ UnbiasedAIE D (fun k i => k ≠ i) w v :=
  thm_AIE D _ (fun _ h => h rfl) (exists_pair_ne U) w v

/-- **thm:AIE fails for the empty network.** With [no edges](goal), `AIE = 0` and [the zero
estimator `w = v = 0` is unbiased for the AIE](goal). -/
theorem thm_AIE_empty : UnbiasedAIE D (fun _ _ => False) (fun _ => 0) (fun _ => 0) := by
  intro θ hθ
  have hγ : ∀ k i, θ.γ k i = 0 := fun k i => by
    by_contra h; exact hθ k i h
  have h0 : linEst (fun _ => (0 : ℝ)) (fun _ => 0) θ = fun _ => 0 :=
    funext fun z => by simp [linEst]
  rw [h0, D.E_const, aie_eq]
  simp [hγ]

/-- **thm:AIE_2.** For [an irreflexive network](hyp:hirr), if [`E z_i < 1`](hyp:hp), [`ρ_i ≠
0`](hyp:hρ) and [`E[(1 − z_i) z_k] = ρ_i E[1 − z_i]` on every edge](hyp:hcond), then [`(1/n) Σ
(1 − z_i)/(ρ_i E[1 − z_i]) (Y_i − α_i)` is unbiased for the AIE](goal). -/
theorem thm_AIE_2 (ρ : U → ℝ) (hirr : ∀ i, ¬ E i i) (hp : ∀ i, pr D i < 1)
    (hρ : ∀ i, ρ i ≠ 0) (hcond : ∀ k i, E k i → pr D k - mm D i k = ρ i * (1 - pr D i)) :
    UnbiasedAIEAdj D E (fun _ => 0) (fun i => 1 / (nU U * ρ i * (1 - pr D i))) := by
  rw [unbiasedAIEAdj_iff_coef D E hirr]
  refine ⟨fun i => zero_mul _, fun k i hE => ?_⟩
  have hn := (nU_pos i).ne'
  have h0 := hρ i
  have h1 : 1 - pr D i ≠ 0 := by linarith [hp i]
  unfold gcoef
  rw [zero_mul, zero_add, hcond k i hE]
  field_simp

/-- **thm:AIE_2 under complete randomization.** Treating [`m` units](hyp:hm) with [`0 < m <
n`](hyp:hm0,hmn) satisfies the condition with `E z_i = m/n` and `ρ_i = m/(n − 1)`, so [the
thm:AIE_2 estimator with these values is unbiased for the AIE](goal) on [any irreflexive
network](hyp:hirr). -/
theorem thm_AIE_2_crd (m : ℕ) (hm : m ≤ Fintype.card U) (hm0 : 0 < m)
    (hmn : m < Fintype.card U) (hirr : ∀ i, ¬ E i i) :
    UnbiasedAIEAdj (crd m hm) E (fun _ => 0)
      (fun _ => 1 / (nU U * ((m : ℝ) / (nU U - 1)) * (1 - (m : ℝ) / nU U))) := by
  have hn2 := two_le_nU hm0 hmn
  have hN1 : nU U - 1 ≠ 0 := by linarith
  have hN : nU U ≠ 0 := by linarith
  have hm0' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hmn' : (m : ℝ) < nU U := by unfold nU; exact_mod_cast hmn
  have hpr : ∀ i, pr (crd m hm) i = (m : ℝ) / nU U := fun i => pr_crd m hm i
  have h := thm_AIE_2 (crd m hm) E (fun _ => (m : ℝ) / (nU U - 1)) hirr
    (fun i => by rw [hpr, div_lt_one (by linarith)]; exact hmn')
    (fun _ => div_ne_zero hm0'.ne' hN1) (fun k i hE => by
      have hik : i ≠ k := Ne.symm (ne_of_irrefl hirr hE)
      rw [hpr, hpr, show mm (crd m hm) i k = ((m : ℝ) * ((m : ℝ) - 1)) / (nU U * (nU U - 1)) from
        mm_crd m hm hik]
      field_simp
      ring)
  simp only [hpr] at h
  exact h

end AIE

end YuAiroldiBorgsChayes
