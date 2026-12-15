/-
M9: one bias formula for the whole family of cluster-linear estimators.

The pseudoinverse (SNIPE) estimator analyzed on a graph `Ga` weights each unit by the
clusters meeting its closed neighborhood in `Ga`. When the true interactions follow the
linear model on a possibly different graph `Gv` with equal spillovers, its bias is
`−φ · u_n(Gv, Ga)`, where `u_n` is the average share of true neighbors whose cluster the
analysis cannot see. With `Ga = Gv` the estimator is unbiased; with the empty graph it is
exactly the Horvitz–Thompson estimator and `u_n = b_n`.
-/
module

public import ExperimentLib.Results.Snipe
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]

/-- The [graph with no edges](goal) on a finite population. -/
def Graph.empty (U : Type*) [DecidableEq U] : Graph U where
  N := fun _ => ∅
  symm := by simp
  irrefl := by simp

/-- For [the true graph](hyp:Gv), [the analysis graph](hyp:Ga), [a clustering](hyp:clus)
and [a unit](hyp:i), the [number of the unit's true neighbors whose cluster the analysis
does not see](goal). -/
def uncoveredCount (Gv Ga : Graph U) (clus : U → C) (i : U) : ℕ :=
  ((Gv.N i).filter (fun k => clus k ∉ touching Ga clus i)).card

/-- The [uncovered share `u_n`](goal): the average over all units of the share of true
neighbors whose cluster the analysis on [`Ga`](hyp:Ga) cannot see, for [the true
graph](hyp:Gv) and [a clustering](hyp:clus). -/
noncomputable def un (Gv Ga : Graph U) (clus : U → C) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, (uncoveredCount Gv Ga clus i : ℝ) / Gv.degC i

section Proofs

variable (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)

omit [Fintype U] [DecidableEq U] in
/-- `∑_{c ∈ T} E[w_a (w_c − p)] = p(1−p)` if `a ∈ T`, else `0`. -/
lemma sum_E_single_ite (T : Finset C) (a : C) :
    ∑ c ∈ T, (design (C := C) p hp0.le hp1.le).E (fun z => treatInd a z * (treatInd c z - p))
      = if a ∈ T then p * (1 - p) else 0 := by
  simp only [E_single_centered p hp0 hp1, Finset.sum_ite_eq]

variable (Gv Ga : Graph U) (clus : U → C)

omit [Fintype U] [Fintype C] in
include hp0 hp1 in
lemma uncovered_integrand_eq (α : U → ℝ) (τd φ : ℝ) (i : U) (z : C → Bool) :
    linearOutcome Gv α τd φ φ i (lift clus z) * snipeWeight p Ga clus i z
      = (1 / (p * (1 - p))) *
        (α i * ∑ c ∈ touching Ga clus i, (treatInd c z - p)
          + τd * ∑ c ∈ touching Ga clus i, treatInd (clus i) z * (treatInd c z - p)
          + φ / Gv.degC i *
              ∑ k ∈ Gv.N i, ∑ c ∈ touching Ga clus i,
                treatInd (clus k) z * (treatInd c z - p)) := by
  have hp : p ≠ 0 := hp0.ne'
  have h1p : 1 - p ≠ 0 := by linarith
  have hdeg := (Gv.degC_pos i).ne'
  set T := touching Ga clus i
  set S := ∑ c ∈ T, (treatInd c z - p) with hS
  have h1 : ∑ c ∈ T, treatInd (clus i) z * (treatInd c z - p) = treatInd (clus i) z * S := by
    rw [hS, Finset.mul_sum]
  have h2 : ∑ k ∈ Gv.N i, ∑ c ∈ T, treatInd (clus k) z * (treatInd c z - p)
      = (∑ k ∈ Gv.N i, treatInd (clus k) z) * S := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by rw [hS, Finset.mul_sum]
  have hW : snipeWeight p Ga clus i z = S / (p * (1 - p)) := by
    rw [snipeWeight, hS, Finset.sum_div]
  have hlift : ∀ k, (if lift clus z k then (1 : ℝ) else 0) = treatInd (clus k) z :=
    fun _ => rfl
  rw [h1, h2, hW]
  simp only [linearOutcome, treatedShare, hlift]
  field_simp
  ring

omit [Fintype U] in
lemma E_uncovered_unit (α : U → ℝ) (τd φ : ℝ) (i : U) :
    (design (C := C) p hp0.le hp1.le).E
        (fun z => linearOutcome Gv α τd φ φ i (lift clus z) * snipeWeight p Ga clus i z)
      = τd + φ * (((Gv.N i).card : ℝ) - uncoveredCount Gv Ga clus i) / Gv.degC i := by
  have hp : p ≠ 0 := hp0.ne'
  have h1p : 1 - p ≠ 0 := by linarith
  have hdeg := (Gv.degC_pos i).ne'
  rw [(design (C := C) p hp0.le hp1.le).E_congr
    (uncovered_integrand_eq p hp0 hp1 Gv Ga clus α τd φ i)]
  simp only [FiniteDesign.E_const_mul, FiniteDesign.E_add, FiniteDesign.E_sum]
  rw [Finset.sum_congr rfl fun c _ => E_centered p hp0 hp1 c,
    sum_E_single p hp0 hp1 _ _ (mem_touching_self Ga clus i),
    Finset.sum_congr rfl fun k _ => sum_E_single_ite p hp0 hp1 (touching Ga clus i) (clus k),
    Finset.sum_ite]
  simp only [Finset.sum_const, nsmul_eq_mul, add_zero, mul_zero]
  have hcount : (((Gv.N i).filter (fun k => clus k ∈ touching Ga clus i)).card : ℝ)
      = (Gv.N i).card - uncoveredCount Gv Ga clus i := by
    have h := Finset.card_filter_add_card_filter_not (s := Gv.N i)
      (p := fun k => clus k ∈ touching Ga clus i)
    unfold uncoveredCount
    rw [← h]; push_cast; ring
  rw [hcount]
  field_simp
  ring

/-- **One bias formula for the family.** For the linear model on [the true graph](hyp:Gv)
with equal spillovers `φ`, the SNIPE estimator analyzed on [any graph](hyp:Ga) has bias
`−φ · u_n(Gv, Ga)`, for [every treatment probability strictly between zero and
one](hyp:hp0,hp1). -/
theorem uncovered_bias (α : U → ℝ) (τd φ : ℝ) :
    (design (C := C) p hp0.le hp1.le).E (snipeHat p Ga clus (linearOutcome Gv α τd φ φ))
      - gate (linearOutcome Gv α τd φ φ)
      = -φ * un Gv Ga clus := by
  unfold snipeHat gate un
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  simp only [E_uncovered_unit p hp0 hp1 Gv Ga clus α τd φ,
    linearOutcome_gate_unit Gv α τd φ φ]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdeg := (Gv.degC_pos i).ne'
  field_simp
  ring

omit [Fintype C] in
/-- Analyzing on the true graph sees every true neighbor's cluster: `u_n = 0`. -/
theorem un_self : un Gv Gv clus = 0 := by
  unfold un uncoveredCount
  have : ∀ i, (Gv.N i).filter (fun k => clus k ∉ touching Gv clus i) = ∅ := by
    intro i
    rw [Finset.filter_eq_empty_iff]
    intro k hk
    exact not_not.mpr (mem_touching_nbr Gv clus i k hk)
  simp [this]

omit [Fintype C] in
/-- With no analysis graph, a unit sees only its own cluster: `u_n = b_n`. -/
theorem un_empty : un Gv (Graph.empty U) clus = Gv.bn clus := by
  unfold un Graph.bn uncoveredCount Graph.cut touching
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  apply congrArg
  apply Finset.filter_congr
  intro k _
  simp [Graph.empty, eq_comm]

omit [Fintype C] in
include hp0 hp1 in
/-- With no analysis graph, the SNIPE estimate *is* the Horvitz–Thompson estimate, for every
assignment. -/
theorem snipeHat_empty_eq_tauHat (μ : U → (U → Bool) → ℝ) (z : C → Bool) :
    snipeHat p (Graph.empty U) clus μ z = tauHat p clus μ z := by
  have hp : p ≠ 0 := hp0.ne'
  have h1p : 1 - p ≠ 0 := by linarith
  unfold snipeHat tauHat snipeWeight touching
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Graph.empty, insert_empty_eq, Finset.image_singleton, Finset.sum_singleton]
  unfold unitTreatInd
  field_simp
  ring

/-- Corollary: the SNIPE estimator analyzed on the true graph is unbiased under the linear
model with equal spillovers. -/
theorem snipe_true_graph_unbiased (α : U → ℝ) (τd φ : ℝ) :
    (design (C := C) p hp0.le hp1.le).E (snipeHat p Gv clus (linearOutcome Gv α τd φ φ))
      = gate (linearOutcome Gv α τd φ φ) := by
  have h := uncovered_bias p hp0 hp1 Gv Gv clus α τd φ
  rw [un_self, mul_zero, sub_eq_zero] at h
  exact h

end Proofs

end ExperimentLib
