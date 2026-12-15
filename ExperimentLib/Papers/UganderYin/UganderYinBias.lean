/-
M18e: Ugander & Yin (2023), bias under RGCR: the Hájek estimator (§4.3, Theorem 4.17) and the
linear outcome model of M12 (arXiv:2009.02297).

* `hajekY`: the Hájek estimator of a mean outcome (eq. (1.2)), `0` when no unit is exposed
  (`hajekY_eq_hajekMean`: it is M16's `hajekMean` for the two-condition exposure mapping).
* **Theorem 4.17.** For any design with a measure-preserving involution that swaps the two
  exposure conditions (`SwapsConditions`) and a constant unit effect `τ`:
  `hajek_constant_effect_cond` (`E[τ̃ 1_A] = τ Pr(A)`, `A` = both arms have an exposed unit, so
  `E[τ̃ | A] = τ`), and `hajek_constant_effect` (`E τ̃ = τ Pr(some unit is exposed to
  treatment)`). The paper's unconditional `E τ̃ = τ` needs `A` to be sure; **under RGCR it is
  not**: `rgcr_hajek_bias` (`E τ̃ − τ = −τ Pr(no unit exposed to treatment)`) with
  `rgcr_Pr_noExposure_pos` (that probability is at least `2⁻ⁿ`).
* **The linear model (relation to M12).** `exposureSpec_linB`: with interference only along
  edges, full neighborhood exposure is properly specified for `Y_i(z) = a_i + ∑_j B_ij z_j`, so
  the paper's estimator is unbiased under RGCR (`rgcr_unbiased_linB`). For the naive
  (unit-level) HT estimator of M12, `bias_mix_linB`: under any random clustering the bias is
  `−E_θ[cutMass(B, C_θ)]/N = −(1/N) ∑_{ij} B_ij Pr(Cᵢ ≠ Cⱼ)`, the average of M12's `bias_linB`
  over clusterings; `rgcr_naive_bias_bounds`: with nonnegative spillovers along edges, 1-hop-max
  keeps at most the fraction `1 − wᵢ/∑_{B₂(i)} w` of each unit's independent-assignment bias.
-/
module

public import ExperimentLib.Papers.UganderYin.UganderYin
public import ExperimentLib.Results.DiffInMeans
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open Causalean.Experimentation.ExposureMappingInterference

namespace ExperimentLib

variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### The Hájek estimator (eq. (1.2)) -/

section Hajek

variable {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (a : Ω → U → Bool)

/-- The [HT estimate of the population size](goal) `Ŵ = ∑ᵢ 1[σᵢ]/πᵢ`, for [a design](hyp:D),
[the unit assignment](hyp:a) and [exposure conditions](hyp:σ). -/
noncomputable def htW (σ : U → (U → Bool) → Prop) [∀ i, DecidablePred (σ i)] (ω : Ω) : ℝ :=
  ∑ i, expInd a σ i ω / expProb D a σ i

/-- The [Hájek estimator of a mean outcome](goal) (eq. (1.2)),
`μ̃ = (∑ᵢ 1[σᵢ] yᵢ/πᵢ)/(∑ᵢ 1[σᵢ]/πᵢ)`, for [a design](hyp:D), [the unit assignment](hyp:a),
[exposure conditions](hyp:σ) and [outcomes](hyp:y); it is `0` when no unit is exposed. -/
noncomputable def hajekY (σ : U → (U → Bool) → Prop) [∀ i, DecidablePred (σ i)] (y : U → ℝ)
    (ω : Ω) : ℝ :=
  (∑ i, expInd a σ i ω / expProb D a σ i * y i) / htW D a σ ω

omit [DecidableEq U] in
/-- `hajekY` is M16's `hajekMean` for the exposure mapping `condExpo` (outcomes that do not depend
on the exposure level, [`y`](hyp:y)) ([the identity](goal)). -/
theorem hajekY_eq_hajekMean (σ1 σ0 : U → (U → Bool) → Prop) [∀ i, DecidablePred (σ1 i)]
    [∀ i, DecidablePred (σ0 i)] (y : U → ℝ) :
    hajekY D a σ1 y = hajekMean D (fun i _ => y i) (condExpo a σ1 σ0) id (some true) := by
  funext ω
  unfold hajekY hajekMean htW htWeight htTotal Yobs
  simp only [expoInd_condExpo_true, prop_condExpo_true]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- [A measure-preserving involution of the design that swaps the two exposure
conditions](goal): `e` is an involution, `D.p ∘ e = D.p`, and `σ¹ᵢ` holds at `e ω` exactly when
`σ⁰ᵢ` holds at `ω`. At `p = 1/2`, flipping every cluster's arm does this. -/
structure SwapsConditions (σ1 σ0 : U → (U → Bool) → Prop) (e : Ω → Ω) : Prop where
  invol : ∀ ω, e (e ω) = ω
  p_eq : ∀ ω, D.p (e ω) = D.p ω
  swap : ∀ i ω, σ1 i (a (e ω)) ↔ σ0 i (a ω)

variable {D a} {σ1 σ0 : U → (U → Bool) → Prop} [∀ i, DecidablePred (σ1 i)]
  [∀ i, DecidablePred (σ0 i)] {e : Ω → Ω}

omit [Fintype U] [DecidableEq U] [∀ i, DecidablePred (σ1 i)] [∀ i, DecidablePred (σ0 i)] in
lemma SwapsConditions.swap' (h : SwapsConditions D a σ1 σ0 e) (i : U) (ω : Ω) :
    σ0 i (a (e ω)) ↔ σ1 i (a ω) := by
  rw [← h.swap i (e ω), h.invol]

omit [Fintype U] [DecidableEq U] [∀ i, DecidablePred (σ1 i)] [∀ i, DecidablePred (σ0 i)] in
lemma SwapsConditions.E_comp (h : SwapsConditions D a σ1 σ0 e) (X : Ω → ℝ) :
    D.E (fun ω => X (e ω)) = D.E X := by
  let eq : Ω ≃ Ω := ⟨e, e, h.invol, h.invol⟩
  unfold FiniteDesign.E
  rw [← Equiv.sum_comp eq (fun ω => D.p ω * X ω)]
  exact Finset.sum_congr rfl fun ω _ => by simp [eq, h.p_eq]

omit [Fintype U] [DecidableEq U] in
lemma SwapsConditions.expProb_eq (h : SwapsConditions D a σ1 σ0 e) (i : U) :
    expProb D a σ1 i = expProb D a σ0 i := by
  unfold expProb FiniteDesign.Pr
  rw [← h.E_comp]
  exact FiniteDesign.E_congr _ fun ω => by simp [FiniteDesign.ind, h.swap i ω]

omit [DecidableEq U] in
lemma SwapsConditions.htW_comp (h : SwapsConditions D a σ1 σ0 e) (ω : Ω) :
    htW D a σ1 (e ω) = htW D a σ0 ω := by
  unfold htW expInd
  exact Finset.sum_congr rfl fun i _ => by
    rw [h.expProb_eq i]; simp [FiniteDesign.ind, h.swap i ω]

omit [DecidableEq U] in
lemma SwapsConditions.htW_comp' (h : SwapsConditions D a σ1 σ0 e) (ω : Ω) :
    htW D a σ0 (e ω) = htW D a σ1 ω := by
  rw [← h.htW_comp (e ω), h.invol]

omit [DecidableEq U] in
lemma SwapsConditions.hajekY_comp (h : SwapsConditions D a σ1 σ0 e) (y : U → ℝ) (ω : Ω) :
    hajekY D a σ1 y (e ω) = hajekY D a σ0 y ω := by
  unfold hajekY
  rw [h.htW_comp]
  congr 1
  unfold expInd
  exact Finset.sum_congr rfl fun i _ => by
    rw [h.expProb_eq i]; simp [FiniteDesign.ind, h.swap i ω]

omit [DecidableEq U] in
/-- Shifting every outcome by `τ` shifts the Hájek estimate by `τ` when some unit is exposed. -/
lemma hajekY_add_const (σ : U → (U → Bool) → Prop) [∀ i, DecidablePred (σ i)] (y : U → ℝ)
    (τ : ℝ) (ω : Ω) :
    hajekY D a σ (fun i => y i + τ) ω
      = FiniteDesign.ind (fun ω => htW D a σ ω ≠ 0) ω * τ + hajekY D a σ y ω := by
  unfold hajekY
  have hnum : ∑ i, expInd a σ i ω / expProb D a σ i * (y i + τ)
      = ∑ i, expInd a σ i ω / expProb D a σ i * y i + τ * htW D a σ ω := by
    unfold htW; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hnum]
  by_cases hW : htW D a σ ω = 0
  · simp [FiniteDesign.ind, hW]
  · have hW' : htW D a σ ω ≠ 0 := hW
    simp only [FiniteDesign.ind]
    rw [if_pos hW']
    field_simp
    ring

omit [DecidableEq U] in
/-- **Theorem 4.17, conditional form.** For [a design with a measure-preserving involution
swapping the two exposure conditions](hyp:h) and [a constant unit effect `τ`](hyp:y0,τ) (unit
`i`'s outcomes are `yᵢ + τ` and `yᵢ`), [`E[1_A (μ̃¹ − μ̃⁰)] = τ Pr(A)`](goal), where `A` is the
event that both arms have an exposed unit; so `E[τ̃ | A] = τ`. -/
theorem hajek_constant_effect_cond (h : SwapsConditions D a σ1 σ0 e) (y0 : U → ℝ) (τ : ℝ) :
    D.E (fun ω => FiniteDesign.ind (fun ω => htW D a σ1 ω ≠ 0 ∧ htW D a σ0 ω ≠ 0) ω *
        (hajekY D a σ1 (fun i => y0 i + τ) ω - hajekY D a σ0 y0 ω))
      = τ * D.Pr (fun ω => htW D a σ1 ω ≠ 0 ∧ htW D a σ0 ω ≠ 0) := by
  set A := fun ω => htW D a σ1 ω ≠ 0 ∧ htW D a σ0 ω ≠ 0
  have hA : ∀ ω, A (e ω) ↔ A ω := fun ω => by
    simp only [A, h.htW_comp, h.htW_comp']; exact and_comm
  have hpt : ∀ ω, FiniteDesign.ind A ω *
      (hajekY D a σ1 (fun i => y0 i + τ) ω - hajekY D a σ0 y0 ω)
      = τ * FiniteDesign.ind A ω + (FiniteDesign.ind A ω * hajekY D a σ1 y0 ω
        - FiniteDesign.ind A ω * hajekY D a σ0 y0 ω) := fun ω => by
    rw [hajekY_add_const]
    by_cases hω : A ω
    · have : htW D a σ1 ω ≠ 0 := hω.1
      simp [FiniteDesign.ind, hω, this]; ring
    · simp [FiniteDesign.ind, hω]
  have hsym : D.E (fun ω => FiniteDesign.ind A ω * hajekY D a σ1 y0 ω)
      = D.E (fun ω => FiniteDesign.ind A ω * hajekY D a σ0 y0 ω) := by
    rw [← h.E_comp]
    refine FiniteDesign.E_congr _ fun ω => ?_
    rw [h.hajekY_comp]
    simp only [FiniteDesign.ind, hA ω]
  rw [D.E_congr hpt, FiniteDesign.E_add, FiniteDesign.E_sub, hsym, FiniteDesign.E_const_mul]
  unfold FiniteDesign.Pr
  ring

omit [DecidableEq U] in
/-- **Theorem 4.17, unconditional form (corrected).** Under the same conditions, with the
convention `μ̃ = 0` when no unit is exposed, [`E(μ̃¹ − μ̃⁰) = τ Pr(some unit is exposed to
treatment)`](goal): the bias is `−τ Pr(Ŵ¹ = 0)`. -/
theorem hajek_constant_effect (h : SwapsConditions D a σ1 σ0 e) (y0 : U → ℝ) (τ : ℝ) :
    D.E (fun ω => hajekY D a σ1 (fun i => y0 i + τ) ω - hajekY D a σ0 y0 ω)
      = τ * D.Pr (fun ω => htW D a σ1 ω ≠ 0) := by
  have hsym : D.E (hajekY D a σ1 y0) = D.E (hajekY D a σ0 y0) := by
    rw [← h.E_comp]; exact FiniteDesign.E_congr _ fun ω => h.hajekY_comp y0 ω
  rw [FiniteDesign.E_sub, FiniteDesign.E_congr _ fun ω => hajekY_add_const σ1 y0 τ ω,
    FiniteDesign.E_add, hsym, FiniteDesign.E_mul_const]
  unfold FiniteDesign.Pr
  ring

end Hajek

/-! ### Theorem 4.17 under RGCR -/

/-- Flipping every cluster's arm. -/
def flipArms {Θ : Type*} (x : Θ × (U → Bool)) : Θ × (U → Bool) := (x.1, fun c => !x.2 c)

omit [Fintype U] in
lemma fullExp_flip (G : Graph U) (x : Bool) (i : U) (z : U → Bool) :
    fullExp G x i (fun j => !z j) ↔ fullExp G (!x) i z := by
  unfold fullExp
  refine forall₂_congr fun j _ => ?_
  cases x <;> cases h : z j <;> simp [h]

/-- At [`p = 1/2`](goal), flipping every cluster's arm swaps full neighborhood exposure to
treatment and to control under RGCR on [a graph](hyp:G) with [weights](hyp:w). -/
theorem rgcr_swapsConditions (G : Graph U) (w : U → ℕ) :
    SwapsConditions (rgcrDesign w (1 / 2) (by norm_num) (by norm_num)) (rgcrAssign G w)
      (fullExp G true) (fullExp G false) flipArms where
  invol x := by simp [flipArms]
  p_eq x := by
    simp only [rgcrDesign, mixDesign, compoundCore, flipArms, design, clusterDesign,
      bernoulliDesign, prodDesign_p, coinDesign]
    congr 1
    exact Finset.prod_congr rfl fun c _ => by cases x.2 c <;> norm_num
  swap i x := by
    change fullExp G true i (fun j => !(x.2 (hopMax G w x.1 j))) ↔ _
    exact fullExp_flip G true i _

/-- **No unit is exposed to treatment with positive probability** under RGCR on [a
graph](hyp:G) with [nonempty population](hyp:hU) and [`0 ≤ p < 1`](hyp:hp0,hp1): [at least
`(1 − p)^n`](goal) (all clusters in control). -/
theorem rgcr_Pr_noExposure_pos (G : Graph U) (w : U → ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    (1 - p) ^ Fintype.card U
      ≤ (rgcrDesign w p hp0 hp1.le).Pr
          (fun x => htW (rgcrDesign w p hp0 hp1.le) (rgcrAssign G w) (fullExp G true) x = 0) := by
  set D := rgcrDesign w p hp0 hp1.le
  have hsub : ∀ x : Ranking (Tok w) × (U → Bool), (∀ c ∈ (Finset.univ : Finset U), x.2 c = false) →
      htW D (rgcrAssign G w) (fullExp G true) x = 0 := by
    intro x hx
    unfold htW expInd
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [FiniteDesign.ind]
    rw [if_neg]; · simp
    intro hexp
    have := hexp i (G.mem_cnbhd_self i)
    simp [rgcrAssign, lift, hx _ (Finset.mem_univ _)] at this
  refine le_trans (le_of_eq ?_) (D.Pr_mono _ _ hsub)
  unfold D rgcrDesign
  rw [Pr_mixDesign]
  simp only
  rw [FiniteDesign.E_congr _ fun θ => Pr_all_false p hp0 hp1.le Finset.univ,
    FiniteDesign.E_const, Finset.card_univ]

/-- **Theorem 4.17 under RGCR, corrected.** Under RGCR with 1-hop-max on [a graph](hyp:G) with
[positive weights](hyp:hw) at `p = 1/2`, for [a constant unit effect `τ`](hyp:y0,τ):
[`E τ̃ − τ = −τ Pr(no unit exposed to treatment)`](goal), and that probability is at least
`2⁻ⁿ` (`rgcr_Pr_noExposure_pos`). The paper's `E τ̃ = τ` holds given that both arms have exposed
units (`hajek_constant_effect_cond`), not unconditionally. -/
theorem rgcr_hajek_bias (G : Graph U) (w : U → ℕ) (y0 : U → ℝ) (τ : ℝ) :
    (rgcrDesign w (1 / 2) (by norm_num) (by norm_num)).E
        (fun x => hajekY (rgcrDesign w (1 / 2) (by norm_num) (by norm_num)) (rgcrAssign G w)
            (fullExp G true) (fun i => y0 i + τ) x
          - hajekY (rgcrDesign w (1 / 2) (by norm_num) (by norm_num)) (rgcrAssign G w)
            (fullExp G false) y0 x) - τ
      = -τ * (rgcrDesign w (1 / 2) (by norm_num) (by norm_num)).Pr
          (fun x => htW (rgcrDesign w (1 / 2) (by norm_num) (by norm_num)) (rgcrAssign G w)
            (fullExp G true) x = 0) := by
  rw [hajek_constant_effect (rgcr_swapsConditions G w) y0 τ,
    Pr_not (rgcrDesign w (1 / 2) (by norm_num) (by norm_num))
      (fun x => htW (rgcrDesign w (1 / 2) (by norm_num) (by norm_num)) (rgcrAssign G w)
        (fullExp G true) x = 0)]
  ring

/-! ### The linear outcome model (relation to M12) -/

omit [Fintype U] in
/-- **Full neighborhood exposure is properly specified for the linear model** when [interference
runs only along edges](hyp:hB): `Yᵢ(z) = aᵢ + ∑ⱼ Bᵢⱼ zⱼ` with `Bᵢⱼ = 0` for `j ∉ B₁(i)`
([the specification](goal)). -/
theorem exposureSpec_linB [Fintype U] (G : Graph U) (a : U → ℝ) (B : U → U → ℝ)
    (hB : ∀ i j, j ∉ G.cnbhd i → B i j = 0) :
    ExposureSpec (fullExp G true) (fullExp G false) (linB a B) := by
  intro i z
  have key : ∀ x : Bool, fullExp G x i z → linB a B i z = linB a B i (fun _ => x) := by
    intro x hx
    unfold linB
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ G.cnbhd i
    · rw [hx j hj]
    · rw [hB i j hj]; simp
  exact ⟨key true, key false⟩

/-- **The paper's estimator is unbiased under the linear model.** Under RGCR with 1-hop-max on
[a graph](hyp:G) with [positive weights](hyp:hw) and [`0 < p < 1`](hyp:hp0,hp1), if [interference
runs only along edges](hyp:hB), then [`E τ̂_P` is the GATE](goal): whatever the clustering, the
exposure HT estimator has no linear-model bias. -/
theorem rgcr_unbiased_linB (G : Graph U) {w : U → ℕ} (hw : ∀ i, 0 < w i) (p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1) (a : U → ℝ) (B : U → U → ℝ) (hB : ∀ i j, j ∉ G.cnbhd i → B i j = 0) :
    (rgcrDesign w p hp0.le hp1.le).E
        (htExp (rgcrDesign w p hp0.le hp1.le) (rgcrAssign G w) (fullExp G true)
          (fullExp G false) (linB a B)) = gate (linB a B) :=
  rgcr_unbiased G hw p hp0 hp1 _ (exposureSpec_linB G a B hB)

omit [DecidableEq U] in
/-- **The naive HT bias under a random clustering is the average of M12's `bias_linB`.** For
[any random clustering](hyp:M,clusω) and Bernoulli(`p`) cluster randomization with [`0 < p <
1`](hyp:hp0,hp1), the unit-level HT estimator `tauHat` of M12 under [the linear model](hyp:a,B)
has [bias `−(1/N) E_θ cutMass(B, C_θ)`](goal). -/
theorem bias_mix_linB {Θ C : Type*} [Fintype Θ] [Fintype C] [DecidableEq C]
    (M : FiniteDesign Θ) (clusω : Θ → U → C) (a : U → ℝ) (B : U → U → ℝ) (p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1) :
    (mixDesign M fun _ => design (C := C) p hp0.le hp1.le).E
        (fun x => tauHat p (clusω x.1) (linB a B) x.2) - gate (linB a B)
      = -(1 / (Fintype.card U : ℝ)) * M.E (fun θ => cutMass B (clusω θ)) := by
  rw [E_mixDesign, FiniteDesign.E_congr _ fun θ => by
    rw [show (design (C := C) p hp0.le hp1.le).E (fun z => tauHat p (clusω θ) (linB a B) z)
      = gate (linB a B) + -(1 / (Fintype.card U : ℝ)) * cutMass B (clusω θ) by
        rw [← bias_linB (clusω θ) a B p hp0 hp1]; ring]]
  rw [FiniteDesign.E_add, FiniteDesign.E_const, FiniteDesign.E_const_mul]
  ring

omit [DecidableEq U] in
/-- The expected cut mass of a random clustering is `∑_{ij} Bᵢⱼ Pr(Cᵢ ≠ Cⱼ)`. -/
theorem E_cutMass {Θ C : Type*} [Fintype Θ] [DecidableEq C] (M : FiniteDesign Θ)
    (clusω : Θ → U → C) (B : U → U → ℝ) :
    M.E (fun θ => cutMass B (clusω θ))
      = ∑ i, ∑ j, B i j * M.Pr (fun θ => clusω θ i ≠ clusω θ j) := by
  unfold cutMass
  rw [FiniteDesign.E_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [FiniteDesign.E_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold FiniteDesign.Pr
  rw [← FiniteDesign.E_const_mul]
  refine FiniteDesign.E_congr _ fun θ => ?_
  by_cases h : clusω θ i = clusω θ j <;> simp [FiniteDesign.ind, h]

/-- **1-hop-max puts neighbors together** with probability at least [`wᵢ/∑_{B₂(i)} w`](goal),
for [positive weights](hyp:hw) and [a neighbor `j` of `i`](hyp:hj). -/
theorem hopMax_Pr_ne_le (G : Graph U) {w : U → ℕ} (hw : ∀ i, 0 < w i) {i j : U}
    (hj : j ∈ G.cnbhd i) :
    (rankDesign (Tok w)).Pr (fun θ => hopMax G w θ i ≠ hopMax G w θ j)
      ≤ 1 - (w i : ℝ) / ∑ k ∈ G.ball 2 i, (w k : ℝ) := by
  set S := tok w (G.ball 2 i)
  have hS : 0 < S.card :=
    Finset.card_pos.mpr ⟨⟨i, ⟨0, hw i⟩⟩, mem_tok.mpr (G.mem_ball_self 2 i)⟩
  rw [← Pr_top_owner w (G.mem_ball_self 2 i)]
  unfold FiniteDesign.Pr
  rw [← FiniteDesign.E_sum]
  have hpt : ∀ θ, FiniteDesign.ind (fun θ => hopMax G w θ i ≠ hopMax G w θ j) θ
      ≤ 1 - ∑ a : Fin (w i), FiniteDesign.ind
          (fun θ : Ranking (Tok w) => above θ S ⟨i, a⟩ = 0) θ := by
    intro θ
    by_cases h : ∃ a : Fin (w i), above θ S ⟨i, a⟩ = 0
    · obtain ⟨a, ha⟩ := h
      have he : hopMax G w θ i = hopMax G w θ j := by
        rw [hopMax_eq_of_top G hw θ i a ha i (G.mem_cnbhd_self i),
          hopMax_eq_of_top G hw θ i a ha j hj]
      have hle : ∑ a : Fin (w i), FiniteDesign.ind
          (fun θ : Ranking (Tok w) => above θ S ⟨i, a⟩ = 0) θ ≤ 1 := by
        rw [← sum_tok_singleton w i (fun t => FiniteDesign.ind
          (fun θ : Ranking (Tok w) => above θ S t = 0) θ)]
        exact sum_ind_above_le θ (tok_singleton_subset G w i) hS
      have h0 : FiniteDesign.ind (fun θ => hopMax G w θ i ≠ hopMax G w θ j) θ = 0 := by
        simp [FiniteDesign.ind, he]
      rw [h0]
      linarith
    · push Not at h
      have : ∑ a : Fin (w i), FiniteDesign.ind
          (fun θ : Ranking (Tok w) => above θ S ⟨i, a⟩ = 0) θ = 0 :=
        Finset.sum_eq_zero fun a _ => by simp [FiniteDesign.ind, h a]
      rw [this, sub_zero]
      exact FiniteDesign.ind_le_one _ _
  calc (rankDesign (Tok w)).E (FiniteDesign.ind fun θ => hopMax G w θ i ≠ hopMax G w θ j)
      ≤ (rankDesign (Tok w)).E (fun θ => 1 - ∑ a : Fin (w i), FiniteDesign.ind
          (fun θ : Ranking (Tok w) => above θ S ⟨i, a⟩ = 0) θ) := FiniteDesign.E_mono _ hpt
    _ = _ := by rw [FiniteDesign.E_sub, FiniteDesign.E_const]

/-- **RGCR reduces the naive HT bias of M12.** Under 1-hop-max RGCR on [a graph](hyp:G) with
[positive weights](hyp:hw) and Bernoulli(`p`) cluster randomization with [`0 < p <
1`](hyp:hp0,hp1), let [spillovers be nonnegative](hyp:hB0) and [run only along edges](hyp:hB).
Then [the bias of M12's `tauHat` lies between `−(1/N) ∑ᵢ (1 − wᵢ/∑_{B₂(i)} w) ∑_{j ∈ N(i)} Bᵢⱼ`
and `0`](goal). Independent assignment has bias `−(1/N) ∑ᵢ ∑_{j ∈ N(i)} Bᵢⱼ` (M12's `bias_linB`
with singletons), so every unit's contribution shrinks by at least the factor
`1 − wᵢ/∑_{B₂(i)} w`. -/
theorem rgcr_naive_bias_bounds (G : Graph U) {w : U → ℕ} (hw : ∀ i, 0 < w i) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (a : U → ℝ) (B : U → U → ℝ)
    (hB0 : ∀ i j, i ≠ j → 0 ≤ B i j) (hB : ∀ i j, j ∉ G.cnbhd i → B i j = 0) :
    -(1 / (Fintype.card U : ℝ)) * ∑ i, (1 - (w i : ℝ) / ∑ k ∈ G.ball 2 i, (w k : ℝ))
          * ∑ j ∈ G.N i, B i j
        ≤ (rgcrDesign w p hp0.le hp1.le).E
            (fun x => tauHat p (hopMax G w x.1) (linB a B) x.2) - gate (linB a B) ∧
      (rgcrDesign w p hp0.le hp1.le).E
          (fun x => tauHat p (hopMax G w x.1) (linB a B) x.2) - gate (linB a B) ≤ 0 := by
  unfold rgcrDesign
  rw [bias_mix_linB _ _ a B p hp0 hp1, E_cutMass]
  have hN : 0 ≤ 1 / (Fintype.card U : ℝ) := by positivity
  have hterm : ∀ i j, 0 ≤ B i j * (rankDesign (Tok w)).Pr
      (fun θ => hopMax G w θ i ≠ hopMax G w θ j) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [FiniteDesign.Pr, FiniteDesign.ind, FiniteDesign.E]
    · exact mul_nonneg (hB0 i j hij) (FiniteDesign.Pr_nonneg _ _)
  refine ⟨?_, ?_⟩
  · rw [neg_mul, neg_mul, neg_le_neg_iff]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hN
    have hrow : ∀ j, B i j * (rankDesign (Tok w)).Pr
        (fun θ => hopMax G w θ i ≠ hopMax G w θ j)
        ≤ if j ∈ G.N i then (1 - (w i : ℝ) / ∑ k ∈ G.ball 2 i, (w k : ℝ)) * B i j else 0 := by
      intro j
      split_ifs with hj
      · have hne : i ≠ j := fun h => G.irrefl i (h ▸ hj)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right
          (hopMax_Pr_ne_le G hw (Finset.mem_insert_of_mem hj)) (hB0 i j hne)
      · by_cases hij : i = j
        · subst hij; simp [FiniteDesign.Pr, FiniteDesign.ind, FiniteDesign.E]
        · have : j ∉ G.cnbhd i := by
            rw [Graph.mem_cnbhd]; rintro (h | h)
            · exact hij h.symm
            · exact hj h
          rw [hB i j this, zero_mul]
    refine (Finset.sum_le_sum fun j _ => hrow j).trans (le_of_eq ?_)
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
  · rw [neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hN (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => hterm i j))

end ExperimentLib
