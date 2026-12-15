/-
M12d: the difference-in-means estimator under cluster randomization, and Holtz et al.'s
Proposition 1 for it.

Holtz et al. (2025, Management Science 71(1)) state Proposition 1 for the difference in means,
but their Online Appendix C proves it for `E[τ̂_HT]` (M12's `abs_bias_le_indep`). Under Bernoulli
cluster randomization the claim is false for the difference in means
(`holtz_prop1_dim_counterexample`). Under the balanced design with equal-size clusters the
difference in means *is* the Horvitz–Thompson estimator at `p = n₁/K` (`dim_eq_tauHat_of_card`),
so it has HT's exact bias there (`bias_dim_balanced`), and whether clustering reduces its bias
is the same condition as for HT (`abs_bias_dim_balanced_le_iff`). See
`docs/notes/eku-holtz-proof-check.md` §1a.

**Empty arms.** `dim` is the total version: the treated mean minus the control mean when both
arms are nonempty (`BothArms`), and `0` otherwise. The Python `difference_in_means` returns `nan`
on an empty arm, and the note reports `E[DIM | both arms nonempty]`; that is
`condE D (BothArms clus) (dim clus μ)`, which equals `D.E (dim clus μ) / D.Pr (BothArms clus)`
(`condE_dim`). Each expectation theorem says which of the two it uses.

**Link to M16.** With the exposure mapping `armExpo` (a unit's exposure is its cluster's arm),
the treated and control means are Aronow & Samii's Hájek ratios `ŷᵀ(d)/Ŵ(d)` computed from the
observed outcomes (`treatedMean_eq_hajek`, `controlMean_eq_hajek`); with no interference they
are M16's `hajekMean`, and `dim` is `hajekEffect` whenever both arms are nonempty
(`dim_eq_hajekEffect`).
-/
module

public import ExperimentLib.Results.LinearInterference
public import ExperimentLib.Core.Exposure.ExposureHajek
public import ExperimentLib.Statistics.DesignBased.Conditional
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased (condE)

namespace ExperimentLib

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]

/-- Under [a clustering](hyp:clus) and [a cluster assignment](hyp:z), [both arms are
nonempty](goal): some unit is treated and some unit is in control. -/
def BothArms (clus : U → C) (z : C → Bool) : Prop :=
  (∃ i, z (clus i) = true) ∧ ∃ i, z (clus i) = false

instance (clus : U → C) : DecidablePred (BothArms clus) := fun _ => by
  unfold BothArms; infer_instance

/-- For [a clustering](hyp:clus), [potential outcomes](hyp:μ) and [a cluster
assignment](hyp:z), the [mean outcome of the treated units](goal)
`∑ᵢ Dᵢ Yᵢ / ∑ᵢ Dᵢ` (`0` if no unit is treated). -/
noncomputable def treatedMean (clus : U → C) (μ : U → (U → Bool) → ℝ) (z : C → Bool) : ℝ :=
  (∑ i, unitTreatInd clus i z * μ i (lift clus z)) / ∑ i, unitTreatInd clus i z

/-- For [a clustering](hyp:clus), [potential outcomes](hyp:μ) and [a cluster
assignment](hyp:z), the [mean outcome of the control units](goal)
`∑ᵢ (1 − Dᵢ) Yᵢ / ∑ᵢ (1 − Dᵢ)` (`0` if no unit is in control). -/
noncomputable def controlMean (clus : U → C) (μ : U → (U → Bool) → ℝ) (z : C → Bool) : ℝ :=
  (∑ i, (1 - unitTreatInd clus i z) * μ i (lift clus z)) / ∑ i, (1 - unitTreatInd clus i z)

/-- Under [the cluster Bernoulli design](hyp:p,hp0,hp1), [the treated mean is the Hájek mean of
the observed outcomes for the own-treatment exposure](goal) `Dᵢ = z (C(i))`: the equal
inclusion probabilities `p` cancel. -/
theorem treatedMean_eq_hajekMeanObs (clus : U → C) (μ : U → (U → Bool) → ℝ) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (z : C → Bool) :
    treatedMean clus μ z =
      hajekMeanObs (design (C := C) p hp0.le hp1.le) (fun z i => lift clus z i) id
        (fun i z => μ i (lift clus z)) true z := by
  have hind : ∀ i (w : C → Bool),
      expoInd (fun z i => lift clus z i) id i true w = unitTreatInd clus i w := fun i w => by
    simp only [expoInd, expo, FiniteDesign.ind, unitTreatInd, treatInd, lift, id]
    split_ifs <;> simp_all
  rw [hajekMeanObs_eq_of_prop_eq _ _ _ _ _ hp0.ne' fun i => ?_]
  · simp only [hind, treatedMean]
  · have : prop (design (C := C) p hp0.le hp1.le) (fun z i => lift clus z i) id i true =
        (design (C := C) p hp0.le hp1.le).E (expoInd (fun z i => lift clus z i) id i true) := rfl
    rw [this, FiniteDesign.E_congr _ (fun w => hind i w)]
    exact E_unitTreatInd_design clus p hp0 hp1 i

/-- Under [the cluster Bernoulli design](hyp:p,hp0,hp1), [the control mean is the Hájek mean of
the observed outcomes for the own-control exposure](goal). -/
theorem controlMean_eq_hajekMeanObs (clus : U → C) (μ : U → (U → Bool) → ℝ) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (z : C → Bool) :
    controlMean clus μ z =
      hajekMeanObs (design (C := C) p hp0.le hp1.le) (fun z i => lift clus z i) id
        (fun i z => μ i (lift clus z)) false z := by
  have hind : ∀ i (w : C → Bool),
      expoInd (fun z i => lift clus z i) id i false w = 1 - unitTreatInd clus i w := fun i w => by
    simp only [expoInd, expo, FiniteDesign.ind, unitTreatInd, treatInd, lift, id]
    split_ifs <;> simp_all
  rw [hajekMeanObs_eq_of_prop_eq _ _ _ _ _ (sub_ne_zero.mpr hp1.ne') fun i => ?_]
  · simp only [hind, controlMean]
  · have : prop (design (C := C) p hp0.le hp1.le) (fun z i => lift clus z i) id i false =
        (design (C := C) p hp0.le hp1.le).E (expoInd (fun z i => lift clus z i) id i false) := rfl
    rw [this, FiniteDesign.E_congr _ (fun w => hind i w), FiniteDesign.E_sub,
      FiniteDesign.E_const, E_unitTreatInd_design clus p hp0 hp1 i]

/-- For [a clustering](hyp:clus), [potential outcomes](hyp:μ) and [a cluster
assignment](hyp:z), the [difference-in-means estimate](goal): the treated mean minus the control
mean when both arms are nonempty, and `0` otherwise. -/
noncomputable def dim (clus : U → C) (μ : U → (U → Bool) → ℝ) (z : C → Bool) : ℝ :=
  if BothArms clus z then treatedMean clus μ z - controlMean clus μ z else 0

section Basic

variable (clus : U → C)

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma sum_unitTreatInd_pos (z : C → Bool) (h : ∃ i, z (clus i) = true) :
    0 < ∑ i, unitTreatInd clus i z := by
  obtain ⟨i, hi⟩ := h
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
  · unfold unitTreatInd treatInd; split_ifs <;> norm_num
  · simp [unitTreatInd, treatInd, hi]

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma sum_one_sub_unitTreatInd_pos (z : C → Bool) (h : ∃ i, z (clus i) = false) :
    0 < ∑ i, (1 - unitTreatInd clus i z) := by
  obtain ⟨i, hi⟩ := h
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
  · unfold unitTreatInd treatInd; split_ifs <;> norm_num
  · simp [unitTreatInd, treatInd, hi]

omit [DecidableEq U] in
/-- The total version is `0` off `BothArms`, so conditioning on `BothArms` only rescales:
[`E[DIM | both arms nonempty] = E[dim]/Pr(both arms nonempty)`](goal), for [any
design](hyp:D). -/
theorem condE_dim (D : FiniteDesign (C → Bool)) (μ : U → (U → Bool) → ℝ) :
    condE D (BothArms clus) (dim clus μ) = D.E (dim clus μ) / D.Pr (BothArms clus) := by
  unfold condE
  congr 1
  refine D.E_congr fun z => ?_
  unfold dim FiniteDesign.ind
  split_ifs <;> simp

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- **Location invariance.** Adding [a constant `c`](hyp:c) to every potential outcome leaves
[the difference-in-means estimate](goal) unchanged at every assignment (the Horvitz–Thompson
estimate shifts by `c` times a random weight difference; compare `htMean_add_const`). -/
theorem dim_add_const (μ : U → (U → Bool) → ℝ) (c : ℝ) (z : C → Bool) :
    dim clus (fun i d => μ i d + c) z = dim clus μ z := by
  unfold dim
  split_ifs with h
  · have h1 := (sum_unitTreatInd_pos clus z h.1).ne'
    have h0 := (sum_one_sub_unitTreatInd_pos clus z h.2).ne'
    unfold treatedMean controlMean
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    field_simp
    ring
  · rfl

omit [DecidableEq U] in
/-- Hence, under [any design](hyp:D), [`E[DIM | both arms nonempty]`](goal) is invariant to
adding [a constant](hyp:c) to every outcome. -/
theorem condE_dim_add_const (D : FiniteDesign (C → Bool)) (μ : U → (U → Bool) → ℝ) (c : ℝ) :
    condE D (BothArms clus) (dim clus (fun i d => μ i d + c))
      = condE D (BothArms clus) (dim clus μ) := by
  rw [show dim clus (fun i d => μ i d + c) = dim clus μ from funext (dim_add_const clus μ c)]

omit [DecidableEq U] in
/-- [The GATE](goal) is invariant to adding [a constant](hyp:c) to every outcome, so the
difference in means' bias is too. -/
theorem gate_add_const (μ : U → (U → Bool) → ℝ) (c : ℝ) :
    gate (fun i d => μ i d + c) = gate μ := by
  unfold gate
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

end Basic

/-! ### The difference in means as a Hájek contrast (M16) -/

section Hajek

/-- The [exposure mapping of cluster randomization](goal): with traits `θ = clus`, a unit's
exposure is its cluster's arm. -/
def armExpo : (C → Bool) → C → Bool := fun z c => z c

variable (clus : U → C)

omit [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma expoInd_armExpo_true (i : U) (z : C → Bool) :
    expoInd armExpo clus i true z = unitTreatInd clus i z := by
  unfold expoInd expo armExpo FiniteDesign.ind unitTreatInd treatInd
  by_cases h : z (clus i) = true <;> simp [h]

omit [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma expoInd_armExpo_false (i : U) (z : C → Bool) :
    expoInd armExpo clus i false z = 1 - unitTreatInd clus i z := by
  unfold expoInd expo armExpo FiniteDesign.ind unitTreatInd treatInd
  by_cases h : z (clus i) = true <;> simp [h]

omit [Fintype U] [DecidableEq U] in
lemma prop_armExpo_true (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (i : U) :
    prop (design (C := C) p hp0.le hp1.le) armExpo clus i true = p := by
  show (design (C := C) p hp0.le hp1.le).E (expoInd armExpo clus i true) = p
  rw [FiniteDesign.E_congr _ (expoInd_armExpo_true clus i)]
  exact E_unitTreatInd_design clus p hp0 hp1 i

omit [Fintype U] [DecidableEq U] in
lemma prop_armExpo_false (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (i : U) :
    prop (design (C := C) p hp0.le hp1.le) armExpo clus i false = 1 - p := by
  show (design (C := C) p hp0.le hp1.le).E (expoInd armExpo clus i false) = 1 - p
  rw [FiniteDesign.E_congr _ (expoInd_armExpo_false clus i), FiniteDesign.E_sub,
    FiniteDesign.E_const, E_unitTreatInd_design clus p hp0 hp1 i]

omit [DecidableEq U] in
/-- Under Bernoulli(`p`) cluster randomization with [`p` strictly between zero and
one](hyp:hp0,hp1), [the treated mean is the Hájek ratio `ŷᵀ(1)/Ŵ(1)`](goal) of Aronow & Samii
(eq. (15)) for the mapping `armExpo`, computed from the observed outcomes `μᵢ(lift z)`, at every
assignment (both sides are `0` if no unit is treated). -/
theorem treatedMean_eq_hajek (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (μ : U → (U → Bool) → ℝ)
    (z : C → Bool) :
    treatedMean clus μ z
      = htTotalObs (design p hp0.le hp1.le) armExpo clus (fun i z => μ i (lift clus z)) true z
        / htWeight (design p hp0.le hp1.le) armExpo clus true z := by
  unfold treatedMean htTotalObs htWeight
  simp only [expoInd_armExpo_true, prop_armExpo_true clus p hp0 hp1, ← Finset.sum_div]
  rw [div_div_div_cancel_right₀ hp0.ne']

omit [DecidableEq U] in
/-- The control-arm analogue: [the control mean is `ŷᵀ(0)/Ŵ(0)`](goal) for [`p` strictly
between zero and one](hyp:hp0,hp1). -/
theorem controlMean_eq_hajek (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (μ : U → (U → Bool) → ℝ)
    (z : C → Bool) :
    controlMean clus μ z
      = htTotalObs (design p hp0.le hp1.le) armExpo clus (fun i z => μ i (lift clus z)) false z
        / htWeight (design p hp0.le hp1.le) armExpo clus false z := by
  have h1p : 1 - p ≠ 0 := by linarith
  unfold controlMean htTotalObs htWeight
  simp only [expoInd_armExpo_false, prop_armExpo_false clus p hp0 hp1, ← Finset.sum_div]
  rw [div_div_div_cancel_right₀ h1p]

omit [DecidableEq U] in
/-- **The difference in means is M16's Hájek contrast.** With [no interference](hyp:hμ)
(`μᵢ(d) = yᵢ(dᵢ)`) and [`p` strictly between zero and one](hyp:hp0,hp1), at every assignment
where [both arms are nonempty](hyp:hz), [the difference-in-means estimate is
`hajekEffect … true false`](goal). -/
theorem dim_eq_hajekEffect (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (μ : U → (U → Bool) → ℝ)
    (y : U → Bool → ℝ) (hμ : ∀ i d, μ i d = y i (d i)) (z : C → Bool)
    (hz : BothArms clus z) :
    dim clus μ z = hajekEffect (design p hp0.le hp1.le) y armExpo clus true false z := by
  have hy : (fun i (z : C → Bool) => μ i (lift clus z)) = Yobs y armExpo clus :=
    funext fun i => funext fun z => by rw [hμ]; rfl
  rw [dim, if_pos hz, treatedMean_eq_hajek clus p hp0 hp1, controlMean_eq_hajek clus p hp0 hp1,
    hy]
  rfl

end Hajek

/-! ### Balanced design with equal-size clusters: the difference in means is HT -/

section Balanced

variable (clus : U → C)

omit [DecidableEq U] in
/-- With [every cluster of size `m`](hyp:hsize), [a sum of a cluster-level quantity over
units](goal) is `m` times its sum over clusters. -/
lemma sum_comp_clus_of_card (m : ℕ) (hsize : ∀ c, (univ.filter fun i => clus i = c).card = m)
    (g : C → ℝ) : ∑ i, g (clus i) = m * ∑ c, g c := by
  rw [← Finset.sum_fiberwise' univ clus g, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_const, hsize, nsmul_eq_mul]

omit [DecidableEq U] in
lemma card_eq_of_card (m : ℕ) (hsize : ∀ c, (univ.filter fun i => clus i = c).card = m) :
    (Fintype.card U : ℝ) = m * Fintype.card C := by
  have := sum_comp_clus_of_card clus m hsize (fun _ => 1)
  simpa using this

omit [DecidableEq U] in
lemma sum_unitTreatInd_of_card (m n₁ : ℕ)
    (hsize : ∀ c, (univ.filter fun i => clus i = c).card = m) (z : C → Bool)
    (hz : (univ.filter fun c => z c = true).card = n₁) :
    ∑ i, unitTreatInd clus i z = m * n₁ := by
  have hsum : ∑ c, (if z c = true then (1 : ℝ) else 0) = n₁ := by rw [Finset.sum_boole, hz]
  rw [← hsum]
  exact sum_comp_clus_of_card clus m hsize (fun c => if z c = true then (1 : ℝ) else 0)

omit [DecidableEq U] in
/-- With [every cluster of size `m > 0`](hyp:hsize,hm) and [exactly `n₁` of the `K` clusters
treated](hyp:hz), [both arms are nonempty](goal) when [`0 < n₁ < K`](hyp:h0,h1). -/
lemma bothArms_of_card (m n₁ : ℕ) (hsize : ∀ c, (univ.filter fun i => clus i = c).card = m)
    (hm : 0 < m) (h0 : 0 < n₁) (h1 : n₁ < Fintype.card C) (z : C → Bool)
    (hz : (univ.filter fun c => z c = true).card = n₁) : BothArms clus z := by
  have hunit : ∀ c, ∃ i, clus i = c := fun c => by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < (univ.filter fun i => clus i = c).card by
      rw [hsize]; exact hm)
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  constructor
  · obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < (univ.filter fun c => z c = true).card by
      rw [hz]; exact h0)
    obtain ⟨i, hi⟩ := hunit c
    exact ⟨i, hi ▸ (Finset.mem_filter.mp hc).2⟩
  · by_contra hcon
    push Not at hcon
    have hall : ∀ c, z c = true := fun c => by
      obtain ⟨i, rfl⟩ := hunit c
      simpa using hcon i
    rw [Finset.filter_true_of_mem fun c _ => hall c, Finset.card_univ] at hz
    omega

omit [DecidableEq U] in
/-- **Pointwise, the difference in means is HT.** With [every cluster of size `m`](hyp:hsize)
and [exactly `n₁` treated clusters](hyp:hz), [`0 < n₁ < K`](hyp:h0,h1), [the
difference-in-means estimate equals the Horvitz–Thompson estimate at `p = n₁/K`](goal): both
arm sizes are fixed at `m n₁` and `m (K − n₁)`. -/
theorem dim_eq_tauHat_of_card (μ : U → (U → Bool) → ℝ) (m n₁ : ℕ)
    (hsize : ∀ c, (univ.filter fun i => clus i = c).card = m)
    (h0 : 0 < n₁) (h1 : n₁ < Fintype.card C) (z : C → Bool)
    (hz : (univ.filter fun c => z c = true).card = n₁) :
    dim clus μ z = tauHat ((n₁ : ℝ) / Fintype.card C) clus μ z := by
  have hN := card_eq_of_card clus m hsize
  rcases Nat.eq_zero_or_pos m with hm | hm
  · -- No units at all: both sides are `0`.
    have hU : Fintype.card U = 0 := by exact_mod_cast (by simpa [hm] using hN)
    have : IsEmpty U := Fintype.card_eq_zero_iff.mp hU
    simp [dim, BothArms, tauHat]
  have hK1 : (n₁ : ℝ) < Fintype.card C := by exact_mod_cast h1
  have hn0 : (n₁ : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hK0 : (Fintype.card C : ℝ) ≠ 0 := by linarith [(Nat.cast_nonneg n₁ : (0 : ℝ) ≤ n₁)]
  have hKn : (Fintype.card C : ℝ) - n₁ ≠ 0 := by linarith
  have hT := sum_unitTreatInd_of_card clus m n₁ hsize z hz
  have hC : ∑ i, (1 - unitTreatInd clus i z) = m * ((Fintype.card C : ℝ) - n₁) := by
    rw [Finset.sum_sub_distrib, hT]
    simp [hN]
    ring
  rw [dim, if_pos (bothArms_of_card clus m n₁ hsize hm h0 h1 z hz), treatedMean, controlMean,
    hT, hC, tauHat, hN, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_sub_div hK0]
  field_simp

omit [DecidableEq U] in
lemma card_filter_decide_mem {n₁ : ℕ} (S : {S : Finset C // S.card = n₁}) :
    (univ.filter fun c => decide (c ∈ S.val) = true).card = n₁ := by
  simp only [decide_eq_true_eq, Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact S.2

omit [DecidableEq U] in
/-- Under [the balanced design](hyp:hn) with [every cluster of size `m`](hyp:hsize) and [`0 <
n₁ < K`](hyp:h0,h1), [the difference in means (total version) and the Horvitz–Thompson
estimator at `p = n₁/K` have the same expectation](goal). -/
theorem E_dim_balanced (μ : U → (U → Bool) → ℝ) (m n₁ : ℕ)
    (hsize : ∀ c, (univ.filter fun i => clus i = c).card = m) (hn : n₁ ≤ Fintype.card C)
    (h0 : 0 < n₁) (h1 : n₁ < Fintype.card C) :
    (balancedDesign (C := C) n₁ hn).E (dim clus μ)
      = (balancedDesign (C := C) n₁ hn).E (tauHat ((n₁ : ℝ) / Fintype.card C) clus μ) := by
  rw [balancedDesign, Statistics.DesignBased.E_crdOn, Statistics.DesignBased.E_crdOn]
  exact FiniteDesign.E_congr _ fun S =>
    dim_eq_tauHat_of_card clus μ m n₁ hsize h0 h1 _ (card_filter_decide_mem S)

omit [DecidableEq U] in
/-- Under [the balanced design](hyp:hn) with [every cluster of the same positive
size](hyp:hsize,hm) and [`0 < n₁ < K`](hyp:h0,h1), [both arms are nonempty with probability
one](goal). -/
theorem Pr_bothArms_balanced (m n₁ : ℕ)
    (hsize : ∀ c, (univ.filter fun i => clus i = c).card = m) (hm : 0 < m)
    (hn : n₁ ≤ Fintype.card C) (h0 : 0 < n₁) (h1 : n₁ < Fintype.card C) :
    (balancedDesign (C := C) n₁ hn).Pr (BothArms clus) = 1 := by
  rw [FiniteDesign.Pr, balancedDesign, Statistics.DesignBased.E_crdOn,
    FiniteDesign.E_congr _ fun S => show FiniteDesign.ind (BothArms clus) _ = 1 from
      if_pos (bothArms_of_card clus m n₁ hsize hm h0 h1 _ (card_filter_decide_mem S)),
    FiniteDesign.E_const]

omit [DecidableEq U] in
/-- **Under the balanced design, `E[DIM | both arms nonempty]` is `E[τ̂_HT]`.** With [every
cluster of the same positive size](hyp:hsize,hm) and [`0 < n₁ < K`](hyp:h0,h1), [the
conditional expectation of the difference in means is the Horvitz–Thompson expectation at
`p = n₁/K`](goal); conditioning is vacuous here. -/
theorem condE_dim_balanced (μ : U → (U → Bool) → ℝ) (m n₁ : ℕ)
    (hsize : ∀ c, (univ.filter fun i => clus i = c).card = m) (hm : 0 < m)
    (hn : n₁ ≤ Fintype.card C) (h0 : 0 < n₁) (h1 : n₁ < Fintype.card C) :
    condE (balancedDesign (C := C) n₁ hn) (BothArms clus) (dim clus μ)
      = (balancedDesign (C := C) n₁ hn).E (tauHat ((n₁ : ℝ) / Fintype.card C) clus μ) := by
  rw [condE_dim, Pr_bothArms_balanced clus m n₁ hsize hm hn h0 h1, div_one,
    E_dim_balanced clus μ m n₁ hsize hn h0 h1]

omit [DecidableEq U] in
/-- **Exact bias of the difference in means under the balanced design.** With [every cluster
of the same positive size](hyp:hsize,hm) and [`0 < n₁ < K`](hyp:h0,h1), [`E[DIM | both arms
nonempty] − GATE = −(K/(K−1)) · cutMass(B, C)/N`](goal) under `Y_i(z) = a_i + ∑_j B_ij z_j`, as
for HT (`bias_balanced`). -/
theorem bias_dim_balanced (a : U → ℝ) (B : U → U → ℝ) (m n₁ : ℕ)
    (hsize : ∀ c, (univ.filter fun i => clus i = c).card = m) (hm : 0 < m)
    (hn : n₁ ≤ Fintype.card C) (h0 : 0 < n₁) (h1 : n₁ < Fintype.card C) :
    condE (balancedDesign (C := C) n₁ hn) (BothArms clus) (dim clus (linB a B)) - gate (linB a B)
      = -((Fintype.card C : ℝ) / ((Fintype.card C : ℝ) - 1))
          * (1 / (Fintype.card U : ℝ)) * cutMass B clus := by
  rw [condE_dim_balanced clus _ m n₁ hsize hm hn h0 h1, bias_balanced clus a B n₁ hn h0 h1]

/-- **When clustering reduces the difference in means' bias under the balanced design.** Take
[a clustering into `K` clusters of the same positive size](hyp:hsize,hm) with [`0 < n₁ <
K`](hyp:h0,h1) treated clusters, against balanced independent assignment of [`0 < n₁' < N`
units](hyp:h0',h1'). Then [the clustering has no larger absolute bias iff `(K/(K−1))·|cutMass(B,
C)| ≤ (N/(N−1))·|cutMass(B, id)|`](goal), exactly the condition for HT. One-signed spillovers do
not guarantee it (`balanced_dim_fixed_counterexample`), so Holtz et al.'s Proposition 1 does not
carry over to the balanced design, for either estimator. -/
theorem abs_bias_dim_balanced_le_iff (clus : U → C) (a : U → ℝ) (B : U → U → ℝ) (m n₁ : ℕ)
    (hsize : ∀ c, (univ.filter fun i => clus i = c).card = m) (hm : 0 < m)
    (hn : n₁ ≤ Fintype.card C) (h0 : 0 < n₁) (h1 : n₁ < Fintype.card C)
    (n₁' : ℕ) (hn' : n₁' ≤ Fintype.card U) (h0' : 0 < n₁') (h1' : n₁' < Fintype.card U) :
    |condE (balancedDesign (C := C) n₁ hn) (BothArms clus) (dim clus (linB a B))
        - gate (linB a B)|
      ≤ |condE (balancedDesign (C := U) n₁' hn') (BothArms id) (dim id (linB a B))
          - gate (linB a B)|
      ↔ (Fintype.card C : ℝ) / ((Fintype.card C : ℝ) - 1) * |cutMass B clus|
          ≤ (Fintype.card U : ℝ) / ((Fintype.card U : ℝ) - 1) * |cutMass B id| := by
  have hid : ∀ c : U, (univ.filter fun i => id i = c).card = 1 := fun c => by
    simp [Finset.filter_eq']
  rw [bias_dim_balanced clus a B m n₁ hsize hm hn h0 h1,
    bias_dim_balanced id a B 1 n₁' hid one_pos hn' h0' h1']
  have hK : (1 : ℝ) < Fintype.card C := by
    exact_mod_cast (show 1 < Fintype.card C by omega)
  have hN : (1 : ℝ) < Fintype.card U := by
    exact_mod_cast (show 1 < Fintype.card U by omega)
  have hKpos : 0 < (Fintype.card C : ℝ) / ((Fintype.card C : ℝ) - 1) :=
    div_pos (by linarith) (by linarith)
  have hNpos : 0 < (Fintype.card U : ℝ) / ((Fintype.card U : ℝ) - 1) :=
    div_pos (by linarith) (by linarith)
  have hinv : 0 < 1 / (Fintype.card U : ℝ) := by
    apply div_pos one_pos; linarith
  simp only [neg_mul, abs_neg, abs_mul, abs_of_pos hKpos, abs_of_pos hNpos, abs_of_pos hinv]
  rw [mul_right_comm _ (1 / (Fintype.card U : ℝ)), mul_right_comm _ (1 / (Fintype.card U : ℝ)),
    mul_le_mul_iff_of_pos_right hinv]

/-- **A fixed clustering can increase the difference in means' bias under the balanced
design**, with nonnegative spillovers (the sign conditions of Holtz et al.'s Proposition 1). On
four units with spillovers only between the pairs {0,2} and {1,3}, the equal-size clustering
{0,1},{2,3} with one of the two clusters treated has `E[DIM | both arms nonempty] − GATE = −2`,
against `−4/3` for balanced independent assignment of two of the four units; the values are
HT's (`balanced_fixed_counterexample`). -/
theorem balanced_dim_fixed_counterexample :
    let B : Fin 4 → Fin 4 → ℝ := ![![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]]
    let clus : Fin 4 → Fin 2 := ![0, 0, 1, 1]
    (∀ i j, 0 ≤ B i j) ∧
    condE (balancedDesign (C := Fin 2) 1 (by simp)) (BothArms clus) (dim clus (linB 0 B))
      - gate (linB 0 B) = -2 ∧
    condE (balancedDesign (C := Fin 4) 2 (by simp)) (BothArms id) (dim id (linB 0 B))
      - gate (linB 0 B) = -4 / 3 := by
  intro B clus
  refine ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp [B], ?_, ?_⟩
  · rw [bias_dim_balanced clus 0 B 2 1 (by decide) (by norm_num) (by simp) (by norm_num)
      (by simp)]
    simp only [cutMass, Fin.sum_univ_four, B, clus]
    simp
    norm_num
  · rw [bias_dim_balanced id 0 B 1 2 (fun c => by simp [Finset.filter_eq']) (by norm_num)
      (by simp) (by norm_num) (by simp)]
    simp only [cutMass, Fin.sum_univ_four, B]
    simp [Fin.ext_iff]
    norm_num

end Balanced

/-! ### Holtz et al. Proposition 1 is false for the difference in means -/

section Counterexample

lemma sum_fun_fin_succ {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    ∑ z, f z = ∑ z : Fin n → Bool, (f (Fin.cons false z) + f (Fin.cons true z)) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ => add_comm _ _

lemma sum_fun_fin_zero (f : (Fin 0 → Bool) → ℝ) : ∑ z, f z = f Fin.elim0 := by
  rw [Fintype.sum_unique]
  exact congrArg f (Subsingleton.elim _ _)

@[simp] lemma fin_cons_three_two (b : Bool) (z : Fin 2 → Bool) :
    (Fin.cons b z : Fin 3 → Bool) 2 = z 1 := rfl

/-- The instance of `holtz_prop1_dim_counterexample`: three units with zero baselines and
diagonal and a single spillover `B₂₁ = 1`, so `Y₂ = z₁`. -/
def cexB : Fin 3 → Fin 3 → ℝ := ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0]]

/-- The clustering {0,1},{2}. -/
def cexClus : Fin 3 → Fin 2 := ![0, 0, 1]

lemma gate_cex : gate (linB 0 cexB) = 1 / 3 := by
  rw [gate_linB]
  simp [Fin.sum_univ_three, cexB]

lemma E_dim_cex_cluster :
    (design (C := Fin 2) (1 / 2) (by norm_num) (by norm_num)).E (dim cexClus (linB 0 cexB))
      = -1 / 4 := by
  simp only [FiniteDesign.E, design, clusterDesign, bernoulliDesign, prodDesign_p]
  rw [sum_fun_fin_succ, sum_fun_fin_succ, sum_fun_fin_zero]
  simp [Fin.prod_univ_two, coinDesign, dim, BothArms, treatedMean, controlMean, unitTreatInd,
    treatInd, lift, linB, Fin.sum_univ_three, Fin.exists_fin_succ, cexB, -Finset.sum_boole, cexClus]
  norm_num

lemma Pr_bothArms_cex_cluster :
    (design (C := Fin 2) (1 / 2) (by norm_num) (by norm_num)).Pr (BothArms cexClus) = 1 / 2 := by
  simp only [FiniteDesign.Pr, FiniteDesign.E, design, clusterDesign, bernoulliDesign,
    prodDesign_p]
  rw [sum_fun_fin_succ, sum_fun_fin_succ, sum_fun_fin_zero]
  simp [Fin.prod_univ_two, coinDesign, FiniteDesign.ind, BothArms, Fin.exists_fin_succ, cexClus]
  norm_num

lemma E_dim_cex_indep :
    (design (C := Fin 3) (1 / 2) (by norm_num) (by norm_num)).E (dim id (linB 0 cexB))
      = -1 / 8 := by
  simp only [FiniteDesign.E, design, clusterDesign, bernoulliDesign, prodDesign_p]
  rw [sum_fun_fin_succ, sum_fun_fin_succ, sum_fun_fin_succ, sum_fun_fin_zero]
  simp [Fin.prod_univ_three, coinDesign, dim, BothArms, treatedMean, controlMean, unitTreatInd,
    treatInd, lift, linB, Fin.sum_univ_three, Fin.exists_fin_succ, cexB, -Finset.sum_boole]
  norm_num

lemma Pr_bothArms_cex_indep :
    (design (C := Fin 3) (1 / 2) (by norm_num) (by norm_num)).Pr (BothArms (id : Fin 3 → Fin 3))
      = 3 / 4 := by
  simp only [FiniteDesign.Pr, FiniteDesign.E, design, clusterDesign, bernoulliDesign,
    prodDesign_p]
  rw [sum_fun_fin_succ, sum_fun_fin_succ, sum_fun_fin_succ, sum_fun_fin_zero]
  simp [Fin.prod_univ_three, coinDesign, FiniteDesign.ind, BothArms, Fin.exists_fin_succ]
  norm_num

/-- **Holtz et al.'s Proposition 1 is false for the difference in means.** On three units with
zero baselines and diagonal and one nonnegative spillover `B₂₁ = 1`, the sign conditions hold
(off-diagonal entries one-signed, diagonal entries one-signed), yet at `p = 1/2` [the
clustering {0,1},{2} gives `E[DIM | both arms nonempty] − GATE = −5/6`, against `−1/2` under
independent assignment](goal), a strictly larger absolute bias. The Horvitz–Thompson biases,
which Holtz et al.'s Online Appendix C actually computes, are both `−1/3` (`bias_linB`). -/
theorem holtz_prop1_dim_counterexample :
    let Dc := design (C := Fin 2) (1 / 2) (by norm_num) (by norm_num)
    let Di := design (C := Fin 3) (1 / 2) (by norm_num) (by norm_num)
    (OneSignedSpillovers cexB ∧ ∀ i, 0 ≤ cexB i i) ∧
    condE Dc (BothArms cexClus) (dim cexClus (linB 0 cexB)) - gate (linB 0 cexB) = -5 / 6 ∧
    condE Di (BothArms id) (dim id (linB 0 cexB)) - gate (linB 0 cexB) = -1 / 2 ∧
    |condE Di (BothArms id) (dim id (linB 0 cexB)) - gate (linB 0 cexB)|
      < |condE Dc (BothArms cexClus) (dim cexClus (linB 0 cexB)) - gate (linB 0 cexB)| ∧
    Dc.E (tauHat (1 / 2) cexClus (linB 0 cexB)) - gate (linB 0 cexB) = -1 / 3 ∧
    Di.E (tauHat (1 / 2) id (linB 0 cexB)) - gate (linB 0 cexB) = -1 / 3 := by
  intro Dc Di
  have hc : condE Dc (BothArms cexClus) (dim cexClus (linB 0 cexB)) - gate (linB 0 cexB)
      = -5 / 6 := by
    rw [condE_dim, E_dim_cex_cluster, Pr_bothArms_cex_cluster, gate_cex]; norm_num
  have hi : condE Di (BothArms id) (dim id (linB 0 cexB)) - gate (linB 0 cexB) = -1 / 2 := by
    rw [condE_dim, E_dim_cex_indep, Pr_bothArms_cex_indep, gate_cex]; norm_num
  refine ⟨⟨Or.inl fun i j _ => ?_, fun i => ?_⟩, hc, hi, ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [cexB]
  · fin_cases i <;> simp [cexB]
  · rw [hc, hi]; norm_num [abs_of_neg]
  · rw [bias_linB cexClus 0 cexB (1 / 2) (by norm_num) (by norm_num)]
    simp [cutMass, Fin.sum_univ_three, cexB, cexClus]
    norm_num
  · rw [bias_linB id 0 cexB (1 / 2) (by norm_num) (by norm_num)]
    simp [cutMass, Fin.sum_univ_three, cexB]
    norm_num

/-- The same instance under the total convention (`dim = 0` when an arm is empty): [the biases
are `−7/12` (clustered) and `−11/24` (independent)](goal), so the counterexample does not depend
on conditioning on nonempty arms. -/
theorem holtz_prop1_dim_counterexample_total :
    (design (C := Fin 2) (1 / 2) (by norm_num) (by norm_num)).E (dim cexClus (linB 0 cexB))
        - gate (linB 0 cexB) = -7 / 12 ∧
    (design (C := Fin 3) (1 / 2) (by norm_num) (by norm_num)).E (dim id (linB 0 cexB))
        - gate (linB 0 cexB) = -11 / 24 := by
  rw [E_dim_cex_cluster, E_dim_cex_indep, gate_cex]
  norm_num

end Counterexample

end ExperimentLib

/-! ### Deprecated names

These names were `export`ed here before JRN-696. They are `protected`, so a bare name inside
`namespace ExperimentLib` resolves to the canonical declaration when that is opened. -/

namespace ExperimentLib

@[deprecated (since := "2026-12-13")]
protected alias condE := Statistics.DesignBased.condE

end ExperimentLib
