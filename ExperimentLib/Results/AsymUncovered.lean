/-
One bias formula for SNIPE on any analysis graph with asymmetric spillovers.

The SNIPE estimator analyzed on a graph `Ga`, when the truth is the linear exposure model on
`Gv` with treated and control spillovers `φ₁` and `φ₀`, has bias

  `(φ₁ − φ₀)(2p − 1) · b_n(Gv) − (p φ₁ + (1 − p) φ₀) · u_n(Gv, Ga)`.

It contains M3 (`Ga` empty: Horvitz–Thompson, `−(φ₁(1−p) + φ₀p) b_n`), M8 (`Ga = Gv`:
`(φ₁ − φ₀)(2p − 1) b_n`) and M9 (`φ₁ = φ₀ = φ`: `−φ u_n`).

Per unit, a true neighbor in the unit's own cluster contributes its full spillover, one in a
cluster the analysis sees contributes `2p` of the `φ₁ − φ₀` gap, and one the analysis misses
contributes `p` of it (and none of `φ₀`).
-/
module

public import ExperimentLib.Results.Uncovered
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]

section Proofs

variable (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)

omit [Fintype U] [DecidableEq U] in
/-- Summed over a set containing `a`: `∑_{c ∈ T} E[w_a w_b (w_c − p)]` is `p(1−p)` if `b = a`,
`2p²(1−p)` if `b ≠ a` lies in `T`, and `p²(1−p)` if `b ∉ T`. -/
lemma sum_E_pair_ite (T : Finset C) (a b : C) (ha : a ∈ T) :
    ∑ c ∈ T, (design (C := C) p hp0.le hp1.le).E
        (fun z => treatInd a z * treatInd b z * (treatInd c z - p))
      = if b = a then p * (1 - p)
        else if b ∈ T then 2 * (p * p * (1 - p)) else p * p * (1 - p) := by
  by_cases hbT : b ∈ T
  · rw [sum_E_pair p hp0 hp1 T a b ha hbT]
    split_ifs <;> rfl
  · have hba : b ≠ a := fun h => hbT (h ▸ ha)
    rw [if_neg hba, if_neg hbT]
    simp only [E_pair_centered p hp0 hp1 a b _ (Ne.symm hba)]
    have hsplit : ∀ c, (if c = a ∨ c = b then p * p * (1 - p) else 0)
        = (if a = c then p * p * (1 - p) else 0) + (if b = c then p * p * (1 - p) else 0) := by
      intro c
      by_cases h1 : c = a
      · subst h1; simp [hba, Ne.symm hba]
      · by_cases h2 : c = b
        · subst h2; simp [hba, Ne.symm hba]
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    rw [Finset.sum_congr rfl fun c _ => hsplit c, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.sum_ite_eq, if_pos ha, if_neg hbT]
    ring

variable (Gv Ga : Graph U) (clus : U → C)

omit [Fintype U] [Fintype C] in
include hp0 hp1 in
/-- Pointwise expansion of one unit's SNIPE term on `Ga` under the linear model on `Gv`. -/
lemma asym_integrand_eq (α : U → ℝ) (τd φ₁ φ₀ : ℝ) (i : U) (z : C → Bool) :
    linearOutcome Gv α τd φ₁ φ₀ i (lift clus z) * snipeWeight p Ga clus i z
      = (1 / (p * (1 - p))) *
        (α i * ∑ c ∈ touching Ga clus i, (treatInd c z - p)
          + τd * ∑ c ∈ touching Ga clus i, treatInd (clus i) z * (treatInd c z - p)
          + φ₀ / Gv.degC i *
              ∑ k ∈ Gv.N i, ∑ c ∈ touching Ga clus i, treatInd (clus k) z * (treatInd c z - p)
          + (φ₁ - φ₀) / Gv.degC i *
              ∑ k ∈ Gv.N i, ∑ c ∈ touching Ga clus i,
                treatInd (clus i) z * treatInd (clus k) z * (treatInd c z - p)) := by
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
  have h3 : ∑ k ∈ Gv.N i, ∑ c ∈ T,
        treatInd (clus i) z * treatInd (clus k) z * (treatInd c z - p)
      = treatInd (clus i) z * (∑ k ∈ Gv.N i, treatInd (clus k) z) * S := by
    calc ∑ k ∈ Gv.N i, ∑ c ∈ T,
          treatInd (clus i) z * treatInd (clus k) z * (treatInd c z - p)
        = ∑ k ∈ Gv.N i, (treatInd (clus i) z * treatInd (clus k) z) * S :=
          Finset.sum_congr rfl fun k _ => by rw [hS, Finset.mul_sum]
      _ = treatInd (clus i) z * (∑ k ∈ Gv.N i, treatInd (clus k) z) * S := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hW : snipeWeight p Ga clus i z = S / (p * (1 - p)) := by
    rw [snipeWeight, hS, Finset.sum_div]
  have hlift : ∀ k, (if lift clus z k then (1 : ℝ) else 0) = treatInd (clus k) z :=
    fun _ => rfl
  rw [h1, h2, h3, hW]
  simp only [linearOutcome, treatedShare, hlift]
  field_simp
  ring

omit [Fintype U] [Fintype C] in
/-- Splitting a true-neighbor sum three ways: same cluster, another cluster the analysis
sees, and a cluster it misses. -/
lemma sum_three_way (i : U) (f g h : ℝ) :
    ∑ k ∈ Gv.N i, (if clus k = clus i then f
        else if clus k ∈ touching Ga clus i then g else h)
      = f * (((Gv.N i).card : ℝ) - Gv.cut clus i)
        + g * ((Gv.cut clus i : ℝ) - uncoveredCount Gv Ga clus i)
        + h * uncoveredCount Gv Ga clus i := by
  set T := touching Ga clus i
  rw [Finset.sum_ite, Finset.sum_ite, Finset.filter_filter, Finset.filter_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hsame := Finset.card_filter_add_card_filter_not (s := Gv.N i)
    (p := fun k => clus k = clus i)
  have hcut : ((Gv.N i).filter (fun k => ¬ clus k = clus i)).card = Gv.cut clus i := rfl
  have hunc : ((Gv.N i).filter (fun k => ¬ clus k = clus i ∧ ¬ clus k ∈ T)).card
      = uncoveredCount Gv Ga clus i := by
    unfold uncoveredCount
    congr 1
    refine Finset.filter_congr fun k _ => ?_
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨fun hk => h ?_, h⟩
      rw [hk]; exact mem_touching_self Ga clus i
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Gv.N i).filter (fun k => ¬ clus k = clus i)) (p := fun k => clus k ∈ T)
  rw [Finset.filter_filter, Finset.filter_filter, hunc, hcut] at hsplit
  rw [hunc]
  have e1 : (((Gv.N i).filter (fun k => clus k = clus i)).card : ℝ)
      = (Gv.N i).card - Gv.cut clus i := by
    rw [← hsame, hcut]; push_cast; ring
  have e2 : (((Gv.N i).filter (fun k => ¬ clus k = clus i ∧ clus k ∈ T)).card : ℝ)
      = Gv.cut clus i - uncoveredCount Gv Ga clus i := by
    rw [← hsplit]; push_cast; ring
  rw [e1, e2]
  ring

omit [Fintype U] in
/-- Expectation of one unit's SNIPE term on `Ga` under the linear model on `Gv`. -/
lemma E_asym_unit (α : U → ℝ) (τd φ₁ φ₀ : ℝ) (i : U) :
    (design (C := C) p hp0.le hp1.le).E
        (fun z => linearOutcome Gv α τd φ₁ φ₀ i (lift clus z) * snipeWeight p Ga clus i z)
      = τd + (φ₀ * (((Gv.N i).card : ℝ) - uncoveredCount Gv Ga clus i)
          + (φ₁ - φ₀) * (((Gv.N i).card : ℝ) - Gv.cut clus i + 2 * p * Gv.cut clus i
            - p * uncoveredCount Gv Ga clus i)) / Gv.degC i := by
  have hp : p ≠ 0 := hp0.ne'
  have h1p : 1 - p ≠ 0 := by linarith
  have hdeg := (Gv.degC_pos i).ne'
  have hT := mem_touching_self Ga clus i
  rw [(design (C := C) p hp0.le hp1.le).E_congr
    (asym_integrand_eq p hp0 hp1 Gv Ga clus α τd φ₁ φ₀ i)]
  simp only [FiniteDesign.E_const_mul, FiniteDesign.E_add, FiniteDesign.E_sum]
  rw [Finset.sum_congr rfl fun c _ => E_centered p hp0 hp1 c,
    sum_E_single p hp0 hp1 _ _ hT,
    Finset.sum_congr rfl fun k _ => sum_E_single_ite p hp0 hp1 (touching Ga clus i) (clus k),
    Finset.sum_congr rfl fun k _ => sum_E_pair_ite p hp0 hp1 _ _ (clus k) hT]
  have hcov : ∑ k ∈ Gv.N i, (if clus k ∈ touching Ga clus i then p * (1 - p) else 0)
      = ∑ k ∈ Gv.N i, (if clus k = clus i then p * (1 - p)
          else if clus k ∈ touching Ga clus i then p * (1 - p) else 0) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : clus k = clus i
    · rw [if_pos hk, if_pos (hk ▸ hT)]
    · rw [if_neg hk]
  rw [hcov, sum_three_way Gv Ga clus i, sum_three_way Gv Ga clus i]
  simp only [Finset.sum_const_zero]
  field_simp
  ring

/-- **SNIPE bias on any analysis graph, asymmetric spillovers.** For the linear model on
[the true graph](hyp:Gv) with [treated and control spillovers](hyp:φ₁,φ₀), the SNIPE
estimator analyzed on [any graph](hyp:Ga) has bias
`(φ₁ − φ₀)(2p − 1) · b_n(Gv) − (p φ₁ + (1 − p) φ₀) · u_n(Gv, Ga)`, for [every treatment
probability strictly between zero and one](hyp:hp0,hp1). -/
theorem asym_uncovered_bias (α : U → ℝ) (τd φ₁ φ₀ : ℝ) :
    (design (C := C) p hp0.le hp1.le).E (snipeHat p Ga clus (linearOutcome Gv α τd φ₁ φ₀))
      - gate (linearOutcome Gv α τd φ₁ φ₀)
      = (φ₁ - φ₀) * (2 * p - 1) * Gv.bn clus - (p * φ₁ + (1 - p) * φ₀) * un Gv Ga clus := by
  unfold snipeHat gate un
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  simp only [E_asym_unit p hp0 hp1 Gv Ga clus α τd φ₁ φ₀,
    linearOutcome_gate_unit Gv α τd φ₁ φ₀]
  rw [Graph.bn, ← mul_sub, ← Finset.sum_sub_distrib]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdeg := (Gv.degC_pos i).ne'
  field_simp
  ring

/-- M8 is the case `Ga = Gv`. -/
theorem asym_uncovered_bias_self (α : U → ℝ) (τd φ₁ φ₀ : ℝ) :
    (design (C := C) p hp0.le hp1.le).E (snipeHat p Gv clus (linearOutcome Gv α τd φ₁ φ₀))
      - gate (linearOutcome Gv α τd φ₁ φ₀)
      = (φ₁ - φ₀) * (2 * p - 1) * Gv.bn clus := by
  rw [asym_uncovered_bias p hp0 hp1 Gv Gv clus, un_self]
  ring

/-- M9 is the case `φ₁ = φ₀`. -/
theorem asym_uncovered_bias_equal (α : U → ℝ) (τd φ : ℝ) :
    (design (C := C) p hp0.le hp1.le).E (snipeHat p Ga clus (linearOutcome Gv α τd φ φ))
      - gate (linearOutcome Gv α τd φ φ)
      = -φ * un Gv Ga clus := by
  rw [asym_uncovered_bias p hp0 hp1 Gv Ga clus]
  ring

/-- M3 is the case of the empty analysis graph, where SNIPE is Horvitz–Thompson and
`u_n = b_n`. -/
theorem asym_uncovered_bias_empty (α : U → ℝ) (τd φ₁ φ₀ : ℝ) :
    (design (C := C) p hp0.le hp1.le).E
        (snipeHat p (Graph.empty U) clus (linearOutcome Gv α τd φ₁ φ₀))
      - gate (linearOutcome Gv α τd φ₁ φ₀)
      = -(φ₁ * (1 - p) + φ₀ * p) * Gv.bn clus := by
  rw [asym_uncovered_bias p hp0 hp1 Gv (Graph.empty U) clus, un_empty]
  ring

end Proofs

end ExperimentLib
