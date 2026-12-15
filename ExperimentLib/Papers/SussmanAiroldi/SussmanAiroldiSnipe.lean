/-
M20: Sussman & Airoldi's estimation theory (arXiv:1702.03578, §§5–6) applied to the GATE under
M12's linear model, and the SNIPE estimator (M8). See
`../docs/notes/sussman-airoldi-proof-check.md`.

Under ANAIA (`anaia_iff_linB`: M12's `linB` with `B` supported on the network and the diagonal) and
Bernoulli(`p`) cluster randomization:
* `snipe_isLUE`: SNIPE (`snipeHat`, M8) is an LUE of the GATE. (M8's bias
  `(φ₁ − φ₀)(2p − 1) b_n` comes from `linearOutcome`'s interaction term, which is outside ANAIA.)
* `snipe_isMIV`: SNIPE is the MIV LUE of the GATE for every prior that is uncorrelated across units
  and whose second moment `E[Yᵢ(z)²]` does not depend on the assignment (for example
  `Yᵢ(z) = aᵢ + ∑ⱼ Bᵢⱼ(zⱼ − 1/2)` with independent mean-zero coefficients and `p = 1/2`). This is
  the Gauss–Markov situation: SNIPE's weights are affine in the cluster treatments, which is
  exactly the Lagrange condition when the variance is constant.
-/
module

public import ExperimentLib.Papers.SussmanAiroldi.SussmanAiroldiMIV
public import ExperimentLib.Results.Snipe
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]

/-- The [SNIPE weights as a linear estimator](goal): `(1/n) · snipeWeight`. -/
noncomputable def snipeW (p : ℝ) (G : Graph U) (clus : U → C) : (C → Bool) → U → ℝ :=
  fun Z i => (1 / (Fintype.card U : ℝ)) * snipeWeight p G clus i Z

omit [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma treatInd_lift (clus : U → C) (j : U) (Z : C → Bool) :
    treatInd j (lift clus Z) = treatInd (clus j) Z := rfl

omit [Fintype C] in
lemma linEst_snipeW (p : ℝ) (G : Graph U) (clus : U → C) (μ : U → (U → Bool) → ℝ)
    (Z : C → Bool) : linEst (lift clus) (snipeW p G clus) μ Z = snipeHat p G clus μ Z := by
  simp only [linEst, snipeW, snipeHat, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

section Moments

variable (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (G : Graph U) (clus : U → C)

omit [Fintype U] in
lemma E_snipeWeight (i : U) :
    (design (C := C) p hp0.le hp1.le).E (snipeWeight p G clus i) = 0 := by
  unfold snipeWeight
  rw [FiniteDesign.E_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [show (fun Z => (treatInd c Z - p) / (p * (1 - p)))
      = fun Z => (1 / (p * (1 - p))) * (treatInd c Z - p) from funext fun Z => by ring,
    FiniteDesign.E_const_mul, E_centered p hp0 hp1, mul_zero]

omit [Fintype U] in
lemma E_snipeWeight_mul {i : U} {c' : C} (hc : c' ∈ touching G clus i) :
    (design (C := C) p hp0.le hp1.le).E (fun Z => snipeWeight p G clus i Z * treatInd c' Z)
      = 1 := by
  have h1p : 1 - p ≠ 0 := by linarith
  have hp : p * (1 - p) ≠ 0 := mul_ne_zero hp0.ne' h1p
  have : (fun Z => snipeWeight p G clus i Z * treatInd c' Z)
      = fun Z => (1 / (p * (1 - p))) *
        ∑ c ∈ touching G clus i, treatInd c' Z * (treatInd c Z - p) := by
    funext Z
    simp only [snipeWeight, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by field_simp
  rw [this, FiniteDesign.E_const_mul, FiniteDesign.E_sum,
    sum_E_single p hp0 hp1 _ c' hc]
  field_simp

end Moments

/-- **SNIPE is an LUE of the GATE under ANAIA.** Under Bernoulli(`p`) cluster randomization with
[`0 < p < 1`](hyp:hp0,hp1), [SNIPE is unbiased for the GATE for every outcome in the ANAIA
model of the graph](goal) (M12's `linB` with `B` supported on the graph and the diagonal). -/
theorem snipe_isLUE (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (G : Graph U) (clus : U → C) :
    IsLUE (design (C := C) p hp0.le hp1.le) (lift clus) (ANAIA G.toInNbhd) gate
      (snipeW p G clus) := by
  intro μ hμ
  obtain ⟨α, β, γ, rfl⟩ := (anaia_iff _).1 hμ
  unfold linEst gate
  rw [FiniteDesign.E_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpt : ∀ Z, snipeW p G clus Z i * anaiaOut G.toInNbhd α β γ i (lift clus Z)
      = (1 / (Fintype.card U : ℝ)) * (α i * snipeWeight p G clus i Z
        + β i * (snipeWeight p G clus i Z * treatInd (clus i) Z)
        + ∑ j ∈ G.N i, γ i j * (snipeWeight p G clus i Z * treatInd (clus j) Z)) := by
    intro Z
    simp only [snipeW, anaiaOut, treatInd_lift, Graph.toInNbhd]
    ring_nf
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [(design (C := C) p hp0.le hp1.le).E_congr hpt, FiniteDesign.E_const_mul,
    FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_const_mul, FiniteDesign.E_const_mul,
    FiniteDesign.E_sum]
  simp only [FiniteDesign.E_const_mul]
  rw [E_snipeWeight p hp0 hp1 G clus i, E_snipeWeight_mul p hp0 hp1 G clus
    (mem_touching_self G clus i)]
  rw [Finset.sum_congr rfl fun j hj => by
    rw [E_snipeWeight_mul p hp0 hp1 G clus (mem_touching_nbr G clus i j hj)]]
  simp only [anaiaOut, Graph.toInNbhd, treatInd, if_true, Bool.false_eq_true, if_false]
  simp
  left; ring

/-- A representative unit of each cluster touching `i`'s closed neighborhood. -/
noncomputable def touchRep (G : Graph U) (clus : U → C) (i : U) (c : C) : U := by
  classical
  exact if h : ∃ j ∈ insert i (G.N i), clus j = c then h.choose else i

omit [Fintype U] [Fintype C] in
lemma touchRep_spec (G : Graph U) (clus : U → C) {i : U} {c : C}
    (hc : c ∈ touching G clus i) :
    touchRep G clus i c ∈ insert i (G.N i) ∧ clus (touchRep G clus i c) = c := by
  classical
  have h : ∃ j ∈ insert i (G.N i), clus j = c := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc; exact ⟨j, hj, rfl⟩
  unfold touchRep
  rw [dif_pos h]
  exact h.choose_spec

/-- **SNIPE is the MIV LUE of the GATE under ANAIA for homoskedastic uncorrelated priors.** For
[a nonnegative weighting](hyp:hq) of [ANAIA outcomes](hyp:hY) that is [uncorrelated across
units](hyp:hunc) and whose [per-unit second moment is the same at every assignment the design can
produce](hyp:hhom), [SNIPE's integrated variance is no larger than that of any LUE of the
GATE](goal). -/
theorem snipe_isMIV {S : Type*} [Fintype S] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (G : Graph U)
    (clus : U → C) (q : S → ℝ) (hq : ∀ s, 0 ≤ q s) (Y : S → U → (U → Bool) → ℝ)
    (hY : ∀ s, ANAIA G.toInNbhd (Y s))
    (hunc : ∀ z i j, i ≠ j → ∑ s, q s * Y s i z * Y s j z = 0)
    (σ : U → ℝ) (hhom : ∀ i Z, ∑ s, q s * Y s i (lift clus Z) ^ 2 = σ i)
    {w : (C → Bool) → U → ℝ}
    (hw : IsLUE (design (C := C) p hp0.le hp1.le) (lift clus) (ANAIA G.toInNbhd) gate w) :
    ivar (design (C := C) p hp0.le hp1.le) (lift clus) q Y gate (snipeW p G clus)
      ≤ ivar (design (C := C) p hp0.le hp1.le) (lift clus) q Y gate w := by
  classical
  set k : U → ℝ := fun i => σ i * (1 / (Fintype.card U : ℝ)) / (p * (1 - p))
  set R : U → Finset U := fun i => (touching G clus i).image (touchRep G clus i)
  have hR : ∀ i, R i ⊆ insert i (G.N i) := fun i j hj => by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hj
    exact (touchRep_spec G clus hc).1
  have hinj : ∀ i, Set.InjOn (touchRep G clus i) (touching G clus i) := fun i c hc c' hc' h => by
    rw [← (touchRep_spec G clus hc).2, ← (touchRep_spec G clus hc').2, h]
  -- the certificate
  set ν : U → (U → Bool) → ℝ := fun i z =>
    k i * ∑ c ∈ touching G clus i, (treatInd (touchRep G clus i c) z - p)
  have hνA : ANAIA G.toInNbhd ν := by
    refine (anaia_iff _).2 ⟨fun i => -(k i * p * (touching G clus i).card),
      fun i => if i ∈ R i then k i else 0, fun i j => if j ∈ R i then k i else 0, ?_⟩
    funext i z
    simp only [ν, anaiaOut, Graph.toInNbhd]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.sum_image (f := fun j => treatInd j z) (hinj i)]
    have hsplit : ∑ j ∈ R i, treatInd j z
        = (if i ∈ R i then treatInd i z else 0)
          + ∑ j ∈ G.N i, (if j ∈ R i then treatInd j z else 0) := by
      have h := Finset.sum_insert (G.irrefl i)
        (f := fun j => if j ∈ R i then treatInd j z else 0)
      rw [← h, Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hR i)]
    rw [hsplit]
    have hs : k i * ∑ j ∈ G.N i, (if j ∈ R i then treatInd j z else 0)
        = ∑ j ∈ G.N i, (if j ∈ R i then k i else 0) * treatInd j z := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    have hi : k i * (if i ∈ R i then treatInd i z else 0)
        = (if i ∈ R i then k i else 0) * treatInd i z := by split_ifs <;> ring
    linear_combination hi + hs
  refine ivar_le_of_kkt _ (lift clus) q hq Y hY (snipe_isLUE p hp0 hp1 G clus) hw hνA
    fun Z _ i => ?_
  rw [crossMoment_of_uncorr (lift clus) q Y _ Z (fun i j hij => hunc _ i j hij) i, hhom]
  simp only [ν, snipeW, snipeWeight, k, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [treatInd_lift, (touchRep_spec G clus hc).2]
  field_simp

end ExperimentLib
