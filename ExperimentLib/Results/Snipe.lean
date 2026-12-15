/-
M8: the first-order pseudoinverse (SNIPE) estimator under cluster randomization
(Eichhorn, Khan, Ugander & Yu, arXiv:2405.07979, Lemma 3.2 with β = 1), and its exact
bias under the linear exposure model. (Moved from `Papers/EichhornKhanUganderYu/`: a result
used by M9, not a paper formalization.)
-/
module

public import ExperimentLib.Results.LinearExposure
public import Causalean.Experimentation.DesignBased.ProductBlock

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]

/-- For [a graph](hyp:G), [a clustering](hyp:clus) and [a unit](hyp:i), the [clusters
meeting the unit's closed neighborhood](goal) `N_i ∪ {i}`. -/
def touching (G : Graph U) (clus : U → C) (i : U) : Finset C :=
  (insert i (G.N i)).image clus

/-- The [SNIPE weight](goal) of [a unit](hyp:i) under [a cluster assignment](hyp:z):
`∑_{c touching i} (w_c − p) / (p(1−p))`. -/
noncomputable def snipeWeight (p : ℝ) (G : Graph U) (clus : U → C) (i : U) (z : C → Bool) : ℝ :=
  ∑ c ∈ touching G clus i, (treatInd c z - p) / (p * (1 - p))

/-- The [first-order pseudoinverse (SNIPE) estimate](goal) of the GATE:
`(1/n) ∑ᵢ Yᵢ · snipeWeight i`. -/
noncomputable def snipeHat (p : ℝ) (G : Graph U) (clus : U → C) (μ : U → (U → Bool) → ℝ)
    (z : C → Bool) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, μ i (lift clus z) * snipeWeight p G clus i z

section Proofs

variable (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)

omit [Fintype U] [DecidableEq U] in
lemma E_treatInd_design (c : C) : (design (C := C) p hp0.le hp1.le).E (treatInd c) = p := by
  exact clusterDesign_E_unitTreatInd (fun _ : C => p) (fun _ => hp0.le) (fun _ => hp1.le)
    (id : C → C) c

omit [Fintype U] [DecidableEq U] in
lemma E_treatInd_pair_design (a b : C) :
    (design (C := C) p hp0.le hp1.le).E (fun z => treatInd a z * treatInd b z)
      = if a = b then p else p * p := by
  have h := E_pair_design (C := C) (U := C) (id : C → C) p hp0 hp1 a b
  simp only [unitTreatInd, id] at h
  rw [h]
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1.symm h2 | exact absurd h2.symm h1

omit [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma treatInd_sq (c : C) (z : C → Bool) : treatInd c z * treatInd c z = treatInd c z := by
  unfold treatInd; split_ifs <;> simp

omit [Fintype U] [DecidableEq U] in
/-- `E[w_a (w_c − p)] = p(1−p)` if `a = c`, else `0`. -/
lemma E_single_centered (a c : C) :
    (design (C := C) p hp0.le hp1.le).E (fun z => treatInd a z * (treatInd c z - p))
      = if a = c then p * (1 - p) else 0 := by
  have : (fun z => treatInd a z * (treatInd c z - p))
      = fun z => treatInd a z * treatInd c z - treatInd a z * p := by
    funext z; ring
  rw [this, FiniteDesign.E_sub, FiniteDesign.E_mul_const, E_treatInd_pair_design p hp0 hp1,
    E_treatInd_design p hp0 hp1]
  split_ifs <;> ring

omit [Fintype U] [DecidableEq U] in
/-- `E[w_a w_b (w_c − p)]` for three clusters: independence kills every term in which
`c` is a third cluster. -/
lemma E_pair_centered (a b c : C) (hab : a ≠ b) :
    (design (C := C) p hp0.le hp1.le).E
        (fun z => treatInd a z * treatInd b z * (treatInd c z - p))
      = if c = a ∨ c = b then p * p * (1 - p) else 0 := by
  by_cases hca : c = a
  · subst hca
    have : (fun z => treatInd c z * treatInd b z * (treatInd c z - p))
        = fun z => (1 - p) * (treatInd c z * treatInd b z) := by
      funext z
      have h := treatInd_sq c z
      linear_combination (treatInd b z) * h
    rw [this, FiniteDesign.E_const_mul, E_treatInd_pair_design p hp0 hp1, if_neg hab,
      if_pos (Or.inl rfl)]
    ring
  by_cases hcb : c = b
  · subst hcb
    have : (fun z => treatInd a z * treatInd c z * (treatInd c z - p))
        = fun z => (1 - p) * (treatInd a z * treatInd c z) := by
      funext z
      have h := treatInd_sq c z
      linear_combination (treatInd a z) * h
    rw [this, FiniteDesign.E_const_mul, E_treatInd_pair_design p hp0 hp1, if_neg hab,
      if_pos (Or.inr rfl)]
    ring
  rw [if_neg (by tauto)]
  -- independence: the centered indicator of `c` is independent of `w_a w_b`
  have hsplit : (fun z => treatInd a z * treatInd b z * (treatInd c z - p))
      = fun z => (treatInd c z - p) * (treatInd a z * treatInd b z) := by
    funext z; ring
  rw [hsplit]
  simp only [design, clusterDesign, bernoulliDesign]
  rw [FiniteDesign.E_prod_block_mul (fun _ => coinDesign p hp0.le hp1.le) {c}
    (fun z => treatInd c z - p) (fun z => treatInd a z * treatInd b z)]
  · have h0 : (prodDesign fun _ => coinDesign p hp0.le hp1.le).E (fun z => treatInd c z - p)
        = 0 := by
      have := E_treatInd_design (C := C) p hp0 hp1 c
      simp only [design, clusterDesign, bernoulliDesign] at this
      rw [FiniteDesign.E_sub, FiniteDesign.E_const, this, sub_self]
    rw [h0, zero_mul]
  · intro w w' h
    simp [treatInd, h c (Finset.mem_singleton_self c)]
  · intro w w' h
    have ha : w a = w' a := h a (by simpa [Finset.mem_singleton] using Ne.symm hca)
    have hb : w b = w' b := h b (by simpa [Finset.mem_singleton] using Ne.symm hcb)
    simp [treatInd, ha, hb]

omit [Fintype U] [DecidableEq U] in
lemma E_centered (c : C) :
    (design (C := C) p hp0.le hp1.le).E (fun z => treatInd c z - p) = 0 := by
  rw [FiniteDesign.E_sub, FiniteDesign.E_const, E_treatInd_design p hp0 hp1, sub_self]

omit [Fintype U] [DecidableEq U] in
/-- Summed over a set of clusters containing `a`: `∑_c E[w_a (w_c − p)] = p(1−p)`. -/
lemma sum_E_single (T : Finset C) (a : C) (ha : a ∈ T) :
    ∑ c ∈ T, (design (C := C) p hp0.le hp1.le).E (fun z => treatInd a z * (treatInd c z - p))
      = p * (1 - p) := by
  simp only [E_single_centered p hp0 hp1, Finset.sum_ite_eq, if_pos ha]

omit [Fintype U] [DecidableEq U] in
/-- Summed over a set containing `a` and `b`: `p(1−p)` if they coincide, else `2p²(1−p)`. -/
lemma sum_E_pair (T : Finset C) (a b : C) (ha : a ∈ T) (hb : b ∈ T) :
    ∑ c ∈ T, (design (C := C) p hp0.le hp1.le).E
        (fun z => treatInd a z * treatInd b z * (treatInd c z - p))
      = if b = a then p * (1 - p) else 2 * (p * p * (1 - p)) := by
  split_ifs with hba
  · subst hba
    simp only [treatInd_sq]
    exact sum_E_single p hp0 hp1 T b ha
  · have hab : a ≠ b := Ne.symm hba
    simp only [E_pair_centered p hp0 hp1 a b _ hab]
    have hsplit : ∀ c, (if c = a ∨ c = b then p * p * (1 - p) else 0)
        = (if a = c then p * p * (1 - p) else 0) + (if b = c then p * p * (1 - p) else 0) := by
      intro c
      by_cases h1 : c = a
      · subst h1; simp [hab, Ne.symm hab]
      · by_cases h2 : c = b
        · subst h2; simp [hba, Ne.symm hba]
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    rw [Finset.sum_congr rfl fun c _ => hsplit c, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.sum_ite_eq, if_pos ha, if_pos hb]
    ring

variable (G : Graph U) (clus : U → C)

omit [Fintype U] [Fintype C] in
lemma mem_touching_self (i : U) : clus i ∈ touching G clus i :=
  Finset.mem_image_of_mem clus (Finset.mem_insert_self i _)

omit [Fintype U] [Fintype C] in
lemma mem_touching_nbr (i k : U) (hk : k ∈ G.N i) : clus k ∈ touching G clus i :=
  Finset.mem_image_of_mem clus (Finset.mem_insert_of_mem hk)

omit [Fintype U] [Fintype C] in
include hp0 hp1 in
/-- Pointwise expansion of one unit's SNIPE term under the linear model. -/
lemma snipe_integrand_eq (α : U → ℝ) (τd φ₁ φ₀ : ℝ) (i : U) (z : C → Bool) :
    linearOutcome G α τd φ₁ φ₀ i (lift clus z) * snipeWeight p G clus i z
      = (1 / (p * (1 - p))) *
        (α i * ∑ c ∈ touching G clus i, (treatInd c z - p)
          + τd * ∑ c ∈ touching G clus i, treatInd (clus i) z * (treatInd c z - p)
          + φ₀ / G.degC i *
              ∑ k ∈ G.N i, ∑ c ∈ touching G clus i, treatInd (clus k) z * (treatInd c z - p)
          + (φ₁ - φ₀) / G.degC i *
              ∑ k ∈ G.N i, ∑ c ∈ touching G clus i,
                treatInd (clus i) z * treatInd (clus k) z * (treatInd c z - p)) := by
  have hp : p ≠ 0 := hp0.ne'
  have h1p : 1 - p ≠ 0 := by linarith
  have hdeg := (G.degC_pos i).ne'
  set T := touching G clus i
  set S := ∑ c ∈ T, (treatInd c z - p) with hS
  have h1 : ∑ c ∈ T, treatInd (clus i) z * (treatInd c z - p) = treatInd (clus i) z * S := by
    rw [hS, Finset.mul_sum]
  have h2 : ∑ k ∈ G.N i, ∑ c ∈ T, treatInd (clus k) z * (treatInd c z - p)
      = (∑ k ∈ G.N i, treatInd (clus k) z) * S := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by rw [hS, Finset.mul_sum]
  have h3 : ∑ k ∈ G.N i, ∑ c ∈ T,
        treatInd (clus i) z * treatInd (clus k) z * (treatInd c z - p)
      = treatInd (clus i) z * (∑ k ∈ G.N i, treatInd (clus k) z) * S := by
    calc ∑ k ∈ G.N i, ∑ c ∈ T,
          treatInd (clus i) z * treatInd (clus k) z * (treatInd c z - p)
        = ∑ k ∈ G.N i, (treatInd (clus i) z * treatInd (clus k) z) * S :=
          Finset.sum_congr rfl fun k _ => by rw [hS, Finset.mul_sum]
      _ = treatInd (clus i) z * (∑ k ∈ G.N i, treatInd (clus k) z) * S := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hW : snipeWeight p G clus i z = S / (p * (1 - p)) := by
    rw [snipeWeight, hS, Finset.sum_div]
  have hlift : ∀ k, (if lift clus z k then (1 : ℝ) else 0) = treatInd (clus k) z :=
    fun _ => rfl
  rw [h1, h2, h3, hW]
  simp only [linearOutcome, treatedShare, hlift]
  field_simp
  ring

omit [Fintype U] in
/-- Expectation of one unit's SNIPE term under the linear model. -/
lemma E_snipe_unit (α : U → ℝ) (τd φ₁ φ₀ : ℝ) (i : U) :
    (design (C := C) p hp0.le hp1.le).E
        (fun z => linearOutcome G α τd φ₁ φ₀ i (lift clus z) * snipeWeight p G clus i z)
      = τd + φ₀ * (G.N i).card / G.degC i
        + (φ₁ - φ₀) * (((G.N i).card : ℝ) - G.cut clus i + 2 * p * G.cut clus i)
          / G.degC i := by
  have hp : p ≠ 0 := hp0.ne'
  have h1p : 1 - p ≠ 0 := by linarith
  have hdeg := (G.degC_pos i).ne'
  have hT := mem_touching_self G clus i
  rw [(design (C := C) p hp0.le hp1.le).E_congr
    (snipe_integrand_eq p hp0 hp1 G clus α τd φ₁ φ₀ i)]
  simp only [FiniteDesign.E_const_mul, FiniteDesign.E_add, FiniteDesign.E_sum]
  rw [Finset.sum_congr rfl fun c _ => E_centered p hp0 hp1 c,
    sum_E_single p hp0 hp1 _ _ hT,
    Finset.sum_congr rfl fun k hk =>
      sum_E_single p hp0 hp1 _ _ (mem_touching_nbr G clus i k hk),
    Finset.sum_congr rfl fun k hk =>
      sum_E_pair p hp0 hp1 _ _ _ hT (mem_touching_nbr G clus i k hk),
    sum_same_cluster G clus i]
  simp only [Finset.sum_const_zero, Finset.sum_const, nsmul_eq_mul]
  field_simp
  ring

omit [Fintype U] [Fintype C] in
/-- The GATE contribution of one unit under the linear model. -/
lemma linearOutcome_gate_unit (α : U → ℝ) (τd φ₁ φ₀ : ℝ) (i : U) :
    linearOutcome G α τd φ₁ φ₀ i (fun _ => true) - linearOutcome G α τd φ₁ φ₀ i (fun _ => false)
      = τd + φ₁ * ((G.N i).card : ℝ) / G.degC i := by
  simp [linearOutcome, treatedShare]
  ring

/-- **Exact bias of SNIPE under linear exposure.** For [a common treatment probability
strictly between zero and one](hyp:hp0,hp1), the first-order pseudoinverse estimator's
expectation minus the GATE is `(φ₁ − φ₀)(2p − 1) · b_n`. It is unbiased when treated and
control spillovers are equal, for every `p`, and at `p = 1/2` for any spillovers. -/
theorem snipe_bias_linearOutcome (α : U → ℝ) (τd φ₁ φ₀ : ℝ) :
    (design (C := C) p hp0.le hp1.le).E (snipeHat p G clus (linearOutcome G α τd φ₁ φ₀))
      - gate (linearOutcome G α τd φ₁ φ₀)
      = (φ₁ - φ₀) * (2 * p - 1) * G.bn clus := by
  unfold snipeHat gate
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  simp only [E_snipe_unit p hp0 hp1 G clus α τd φ₁ φ₀, linearOutcome_gate_unit G α τd φ₁ φ₀]
  rw [Graph.bn, ← mul_sub, ← Finset.sum_sub_distrib]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdeg := (G.degC_pos i).ne'
  field_simp
  ring

/-- With equal spillovers the SNIPE estimator is unbiased for the GATE, for every `p`. -/
theorem snipe_unbiased_equal (α : U → ℝ) (τd φ : ℝ) :
    (design (C := C) p hp0.le hp1.le).E (snipeHat p G clus (linearOutcome G α τd φ φ))
      = gate (linearOutcome G α τd φ φ) := by
  have h := snipe_bias_linearOutcome p hp0 hp1 G clus α τd φ φ
  rw [sub_self, zero_mul, zero_mul, sub_eq_zero] at h
  exact h

/-- At `p = 1/2` the SNIPE estimator is unbiased under the linear model for any
spillovers. -/
theorem snipe_unbiased_half (α : U → ℝ) (τd φ₁ φ₀ : ℝ) :
    (design (C := C) (1 / 2) (by norm_num) (by norm_num)).E
        (snipeHat (1 / 2) G clus (linearOutcome G α τd φ₁ φ₀))
      = gate (linearOutcome G α τd φ₁ φ₀) := by
  have h := snipe_bias_linearOutcome (1 / 2) (by norm_num) (by norm_num) G clus α τd φ₁ φ₀
  rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, mul_zero, zero_mul, sub_eq_zero] at h
  exact h

end Proofs

end ExperimentLib
