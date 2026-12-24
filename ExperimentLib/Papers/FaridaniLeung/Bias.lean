/-
Faridani & Leung (arXiv 2609.08335 v1): the bias of `θ̂` (Theorem 1, first claim; eq. `Zbias`) and
the unbiasedness of `θ̂*` for `θ₀` (§3.1).

Conditional on the proto-sites, with the design of `Design.lean`. Units are distributed by a
measure `η` on the space, and outcomes are indexed by finite sets of treated points, as in the
paper (`Setting.lean`).

* `abs_thetaHat_sub_le`: under Assumptions 1 and 2, for every draw,
  `|θ̂ − θ̂*| ≤ c(r − δ)^{−γ}·W`, where `δ ≥ sup Δ` and
  `W = n⁻¹ ∑ᵢ Mᵢ/ρᵢ (Dᵢ/p + (1 − Dᵢ)/(1 − p))`. The paper's eq. `Zbias` has `r^{−γ}`, which is
  false (`Witness.zbias_counterexample`): a treated site more than `r` from `Xᵢ` can be closer
  than `r` to a unit in `Xᵢ`'s annulus. `treated_agree` is the corrected geometric step.
* `E_wBound`: `E W = 2` exactly, so `E|θ̂ − θ̂*| ≤ 2c(r − δ)^{−γ}` (`abs_bias_thetaHat_le`) without
  the variance computation of the paper's proof.
* `abs_bias_le_rpow`: if `δ ≤ r/2`, then `(r − δ)^{−γ} ≤ 2^γ r^{−γ}`, so the bound is
  `2^{γ+1}c·r^{−γ}`, and `Pr_abs_thetaHat_sub_ge_le` (Markov) gives Theorem 1's
  `|θ̂ − θ̂*| = O_p(r_n^{−γ})` for any fixed bounded `Δ`, since `sup Δ ≤ r_n/2` eventually.
* `integral_E_thetaStar`: averaging over proto-sites with law `F` as well, `θ̂*` has mean
  `θ₀ = ∫ τ dF`.
-/
module

public import ExperimentLib.Papers.FaridaniLeung.Design
public import ExperimentLib.Papers.FaridaniLeung.Setting

@[expose] public section

open scoped BigOperators
open Finset MeasureTheory
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.FaridaniLeung

/-! ### Bias of `θ̂` (Theorem 1, first claim; eq. `Zbias`) -/

section Bias

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [PseudoMetricSpace E]

open Classical in
/-- [The set `𝐒` of treated points](goal): the positions of the potential sites whose coin is
heads, for [positions](hyp:X), [the radius](hyp:r) and [a draw](hyp:ω). -/
noncomputable def treated (X : ι → E) (r : ℝ) (ω : Ranking ι × (ι → Bool)) : Finset E :=
  (univ.filter fun j => IsPotential X r ω.1 j ∧ ω.2 j = true).image X

omit [DecidableEq ι] in
lemma mem_treated {X : ι → E} {r : ℝ} {ω : Ranking ι × (ι → Bool)} {y : E} :
    y ∈ treated X r ω ↔ ∃ j, (IsPotential X r ω.1 j ∧ ω.2 j = true) ∧ X j = y := by
  simp [treated]

omit [DecidableEq ι] in
lemma treated_subset {X : ι → E} {r : ℝ} {R : Set E} (hX : ∀ i, X i ∈ R)
    (ω : Ranking ι × (ι → Bool)) : (treated X r ω : Set E) ⊆ R := by
  intro y hy
  obtain ⟨j, -, rfl⟩ := mem_treated.mp (Finset.mem_coe.mp hy)
  exact hX j

/-- The [bias weight `W = n⁻¹ ∑ᵢ Mᵢ/ρᵢ (Dᵢ/p + (1 − Dᵢ)/(1 − p))`](goal) for [positions](hyp:X),
[the radius](hyp:r) and [the treatment probability](hyp:p). -/
noncomputable def wBound (X : ι → E) (r p : ℝ) (ω : Ranking ι × (ι → Bool)) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) *
    ∑ i, mInd X r i ω.1 * nCount X r i * (if ω.2 i then 1 / p else 1 / (1 - p))

omit [DecidableEq ι] in
/-- **The corrected geometric step.** If [`i` is a potential site](hyp:hi) and [`x` is within
`δ` of `Xᵢ`](hyp:hx), then [on the ball `B(x, r − δ)` the treated points agree with `{Xᵢ}` (if `i`
is treated) or `∅`](goal). Other potential sites are more than `r` from `Xᵢ` but can be within `r`
of `x`, so the paper's radius `r` must shrink to `r − δ`. -/
lemma treated_agree {X : ι → E} {r δ : ℝ} {θ : Ranking ι} {z : ι → Bool} {i : ι}
    (hi : IsPotential X r θ i) {x : E} (hx : dist x (X i) ≤ δ) (y : E) (hy : dist x y ≤ r - δ) :
    y ∈ treated X r (θ, z) ↔ y ∈ (if z i then ({X i} : Finset E) else ∅) := by
  have key : ∀ j, X j = y → IsPotential X r θ j → j = i := by
    rintro j rfl hj
    by_contra hji
    have := dist_triangle (X i) x (X j)
    rw [dist_comm] at hx
    exact not_isPotential_pair (Ne.symm hji) (by linarith) hi hj
  rw [mem_treated]
  constructor
  · rintro ⟨j, ⟨hj, hzj⟩, hjy⟩
    obtain rfl := key j hjy hj
    simp only at hzj
    simp [hzj, hjy]
  · intro h
    by_cases hz : z i = true
    · simp only [hz, if_true, Finset.mem_singleton] at h
      exact ⟨i, ⟨hi, hz⟩, h.symm⟩
    · simp [hz] at h

variable [MeasurableSpace E]

/-- The [Horvitz–Thompson estimator `θ̂ = n⁻¹ ∑ᵢ μ(Xᵢ, 𝐒) Mᵢ/ρᵢ (Dᵢ/p − (1 − Dᵢ)/(1 − p))`](goal)
for [positions](hyp:X), [the radius](hyp:r), [the treatment probability](hyp:p) and [the outcome
model](hyp:η,Δ,Y). -/
noncomputable def thetaHat (X : ι → E) (r p : ℝ) (η : Measure E) (Δ : Set ℝ)
    (Y : E → Finset E → ℝ) (ω : Ranking ι × (ι → Bool)) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) * ∑ i, mInd X r i ω.1 * nCount X r i *
    armW p (siteMean η Δ Y (X i) (treated X r ω)) (siteMean η Δ Y (X i) (treated X r ω)) (ω.2 i)

/-- [The infeasible estimator `θ̂*`](goal) of §3.1 at the paper's site means `μ(Xᵢ, {Xᵢ})` and
`μ(Xᵢ, ∅)`, for [positions](hyp:X), [the radius](hyp:r), [the treatment probability](hyp:p) and [the
outcome model](hyp:η,Δ,Y). -/
noncomputable def thetaInf (X : ι → E) (r p : ℝ) (η : Measure E) (Δ : Set ℝ)
    (Y : E → Finset E → ℝ) : Ranking ι × (ι → Bool) → ℝ :=
  thetaStar X r p (fun i => siteMean η Δ Y (X i) {X i}) (fun i => siteMean η Δ Y (X i) ∅)

variable {η : Measure E} {Δ : Set ℝ} {X : ι → E} {Y : E → Finset E → ℝ} {R : Set E}
variable {r p c γ δ c₀ M : ℝ}

omit [DecidableEq ι] in
/-- **Eq. `Zbias`, corrected.** Under [Assumption 1](hyp:hY) with [`c ≥ 0`](hyp:hc),
[Assumption 2](hyp:hB), [proto-sites in the region](hyp:hX), and [an annulus within
`δ`](hyp:hΔ) [smaller than `r`](hyp:hδr), if [site `i` is a potential site](hyp:hi), then
[`|μ(Xᵢ, 𝐒) − μ(Xᵢ, {Xᵢ})| ≤ c(r − δ)^{−γ}` when it is treated, and the same with `μ(Xᵢ, ∅)` when it
is not](goal). -/
theorem abs_siteMean_treated_sub_le (hc : 0 ≤ c) (hY : PtSpillover Y c γ)
    (hB : BoundedResponse η Δ R Y c₀ M) (hX : ∀ i, X i ∈ R) (hΔ : ∀ t ∈ Δ, t ≤ δ) (hδr : δ < r)
    {θ : Ranking ι} {z : ι → Bool} {i : ι} (hi : IsPotential X r θ i) :
    |siteMean η Δ Y (X i) (treated X r (θ, z))
        - siteMean η Δ Y (X i) (if z i then {X i} else ∅)| ≤ c * (r - δ) ^ (-γ) := by
  have hb := isBounded_annulus hΔ (X i)
  refine abs_siteMean_sub_le (mul_nonneg hc (Real.rpow_nonneg (by linarith) _))
    (hB.integrableOn hb (treated_subset hX _)) (hB.integrableOn hb ?_) fun x hx => ?_
  · split_ifs
    · simpa using hX i
    · simp
  · exact hY x (r - δ) (by linarith) _ _ (treated_agree hi (hΔ _ hx))

lemma abs_summand_sub_le (hc : 0 ≤ c) (hY : PtSpillover Y c γ)
    (hB : BoundedResponse η Δ R Y c₀ M) (hX : ∀ i, X i ∈ R) (hΔ : ∀ t ∈ Δ, t ≤ δ)
    (hδr : δ < r) (hp0 : 0 < p) (hp1 : p < 1) (ω : Ranking ι × (ι → Bool)) (i : ι) :
    |mInd X r i ω.1 * nCount X r i * armW p (siteMean η Δ Y (X i) (treated X r ω))
        (siteMean η Δ Y (X i) (treated X r ω)) (ω.2 i)
      - mInd X r i ω.1 * nCount X r i *
          armW p (siteMean η Δ Y (X i) {X i}) (siteMean η Δ Y (X i) ∅) (ω.2 i)|
      ≤ c * (r - δ) ^ (-γ) *
          (mInd X r i ω.1 * nCount X r i * (if ω.2 i then 1 / p else 1 / (1 - p))) := by
  obtain ⟨θ, z⟩ := ω
  dsimp only
  by_cases hi : IsPotential X r θ i
  · have hm : mInd X r i θ = 1 := by simp [mInd, FiniteDesign.ind, hi]
    have hkey := abs_siteMean_treated_sub_le (z := z) hc hY hB hX hΔ hδr hi
    have hN : (0 : ℝ) ≤ nCount X r i := Nat.cast_nonneg _
    rw [hm]
    rcases Bool.eq_false_or_eq_true (z i) with hz | hz
    · rw [hz] at hkey
      simp only [if_true] at hkey
      simp only [armW, hz, if_true, one_mul]
      rw [show (nCount X r i : ℝ) * (siteMean η Δ Y (X i) (treated X r (θ, z)) / p)
          - nCount X r i * (siteMean η Δ Y (X i) {X i} / p)
          = (nCount X r i / p) * (siteMean η Δ Y (X i) (treated X r (θ, z))
            - siteMean η Δ Y (X i) {X i}) by ring,
        abs_mul, abs_of_nonneg (div_nonneg hN hp0.le)]
      calc (nCount X r i : ℝ) / p * |siteMean η Δ Y (X i) (treated X r (θ, z))
            - siteMean η Δ Y (X i) {X i}|
          ≤ nCount X r i / p * (c * (r - δ) ^ (-γ)) :=
            mul_le_mul_of_nonneg_left hkey (div_nonneg hN hp0.le)
        _ = _ := by ring
    · rw [hz] at hkey
      simp only [if_false, Bool.false_eq_true] at hkey
      simp only [armW, hz, if_false, Bool.false_eq_true, one_mul]
      have h1 : 0 < 1 - p := by linarith
      rw [show (nCount X r i : ℝ) * -(siteMean η Δ Y (X i) (treated X r (θ, z)) / (1 - p))
          - nCount X r i * -(siteMean η Δ Y (X i) ∅ / (1 - p))
          = -(nCount X r i / (1 - p)) * (siteMean η Δ Y (X i) (treated X r (θ, z))
            - siteMean η Δ Y (X i) ∅) by ring,
        abs_mul, abs_neg, abs_of_nonneg (div_nonneg hN h1.le)]
      calc (nCount X r i : ℝ) / (1 - p) * |siteMean η Δ Y (X i) (treated X r (θ, z))
            - siteMean η Δ Y (X i) ∅|
          ≤ nCount X r i / (1 - p) * (c * (r - δ) ^ (-γ)) :=
            mul_le_mul_of_nonneg_left hkey (div_nonneg hN h1.le)
        _ = _ := by ring
  · have hm : mInd X r i θ = 0 := by simp [mInd, FiniteDesign.ind, hi]
    simp [hm]

/-- **Bias bound, pointwise** (the display after eq. `Zbias`, corrected). Under [Assumption
1](hyp:hY) with [`c ≥ 0`](hyp:hc), [Assumption 2](hyp:hB), [proto-sites in the region](hyp:hX), [an
annulus within `δ`](hyp:hΔ) [smaller than `r`](hyp:hδr) and [`0 < p < 1`](hyp:hp0,hp1), [for every
draw `|θ̂ − θ̂*| ≤ c (r − δ)^{−γ}·W`](goal). The paper has `r^{−γ}`; see
`FaridaniLeungWitness.zbias_counterexample`. -/
theorem abs_thetaHat_sub_le (hc : 0 ≤ c) (hY : PtSpillover Y c γ)
    (hB : BoundedResponse η Δ R Y c₀ M) (hX : ∀ i, X i ∈ R) (hΔ : ∀ t ∈ Δ, t ≤ δ)
    (hδr : δ < r) (hp0 : 0 < p) (hp1 : p < 1) (ω : Ranking ι × (ι → Bool)) :
    |thetaHat X r p η Δ Y ω - thetaInf X r p η Δ Y ω| ≤ c * (r - δ) ^ (-γ) * wBound X r p ω := by
  unfold thetaHat thetaInf thetaStar wBound wStar
  have hn : (0 : ℝ) ≤ 1 / (Fintype.card ι : ℝ) := by positivity
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hn, mul_left_comm,
    Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hn
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact abs_summand_sub_le hc hY hB hX hΔ hδr hp0 hp1 ω i

omit [MeasurableSpace E] in
lemma E_wBound_summand (hr : 0 ≤ r) (hp0 : 0 < p) (hp1 : p < 1) (i : ι) :
    (flDesign ι p hp0.le hp1.le).E
      (fun ω => mInd X r i ω.1 * nCount X r i * (if ω.2 i then 1 / p else 1 / (1 - p))) = 2 := by
  have h := E_flDesign_coin p hp0.le hp1.le (fun θ => mInd X r i θ * (nCount X r i : ℝ))
    (fun d => if d then 1 / p else 1 / (1 - p)) i
  rw [h, mInd_mul_nCount hr]
  have h1 : 1 - p ≠ 0 := by linarith
  simp only [↓reduceIte, Bool.false_eq_true]
  field_simp
  ring

omit [MeasurableSpace E] in
/-- **`E W = 2`.** For [nonempty](hyp:ι) proto-sites, [`r ≥ 0`](hyp:hr) and
[`0 < p < 1`](hyp:hp0,hp1), [the bias weight has mean exactly 2](goal): `1` from `Mᵢ/ρᵢ` times `2`
from the coins. -/
theorem E_wBound [Nonempty ι] (hr : 0 ≤ r) (hp0 : 0 < p) (hp1 : p < 1) :
    (flDesign ι p hp0.le hp1.le).E (wBound X r p) = 2 := by
  unfold wBound
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  simp only [E_wBound_summand hr hp0 hp1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- **Bias bound** (Theorem 1, first claim, corrected). Under the hypotheses of
`abs_thetaHat_sub_le` with [`r ≥ 0`](hyp:hr), [`E|θ̂ − θ̂*| ≤ 2c(r − δ)^{−γ}` and hence
`|E[θ̂ | 𝒳ₙ] − n⁻¹∑τ(Xᵢ)| ≤ 2c(r − δ)^{−γ}`](goal). -/
theorem abs_bias_thetaHat_le [Nonempty ι] (hr : 0 ≤ r) (hc : 0 ≤ c) (hY : PtSpillover Y c γ)
    (hB : BoundedResponse η Δ R Y c₀ M) (hX : ∀ i, X i ∈ R) (hΔ : ∀ t ∈ Δ, t ≤ δ)
    (hδr : δ < r) (hp0 : 0 < p) (hp1 : p < 1) :
    (flDesign ι p hp0.le hp1.le).E
        (fun ω => |thetaHat X r p η Δ Y ω - thetaInf X r p η Δ Y ω|) ≤ 2 * (c * (r - δ) ^ (-γ)) ∧
    |(flDesign ι p hp0.le hp1.le).E (thetaHat X r p η Δ Y)
        - (1 / (Fintype.card ι : ℝ)) * ∑ i, siteEffect η Δ Y (X i)|
      ≤ 2 * (c * (r - δ) ^ (-γ)) := by
  have hE : (flDesign ι p hp0.le hp1.le).E
      (fun ω => |thetaHat X r p η Δ Y ω - thetaInf X r p η Δ Y ω|)
        ≤ 2 * (c * (r - δ) ^ (-γ)) := by
    calc _ ≤ (flDesign ι p hp0.le hp1.le).E (fun ω => c * (r - δ) ^ (-γ) * wBound X r p ω) :=
          FiniteDesign.E_mono _ fun ω => abs_thetaHat_sub_le hc hY hB hX hΔ hδr hp0 hp1 ω
      _ = 2 * (c * (r - δ) ^ (-γ)) := by
          rw [FiniteDesign.E_const_mul, E_wBound hr hp0 hp1]; ring
  refine ⟨hE, ?_⟩
  have hstar := E_thetaStar p hr hp0 hp1 (X := X) (fun i => siteMean η Δ Y (X i) {X i})
    (fun i => siteMean η Δ Y (X i) ∅)
  unfold siteEffect
  rw [← hstar, ← FiniteDesign.E_sub]
  exact (Statistics.DesignBased.abs_E_le_E _ fun ω => le_rfl).trans hE

/-- **`θ̂*` is unbiased for `θ₀`** (§3.1). Let [the proto-sites be random with common law
`F`](hyp:hX), and let [`τ` be `F`-integrable](hyp:hτ). For [`r ≥ 0`](hyp:hr), [`0 < p <
1`](hyp:hp0,hp1) and at least one proto-site, [the mean of `θ̂*` over the proto-sites, the marks and
the coins is `θ₀ = ∫ τ dF`](goal). Independence of the proto-sites is not needed. -/
theorem integral_E_thetaStar [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Measure E} (hr : 0 ≤ r) (hp0 : 0 < p) (hp1 : p < 1) {Xs : ι → Ω → E}
    (hX : ∀ i, MeasurePreserving (Xs i) P F) (hτ : Integrable (siteEffect η Δ Y) F) :
    ∫ ω, (flDesign ι p hp0.le hp1.le).E (thetaInf (fun i => Xs i ω) r p η Δ Y) ∂P
      = ∫ s, siteEffect η Δ Y s ∂F := by
  have h1 : ∀ ω, (flDesign ι p hp0.le hp1.le).E (thetaInf (fun i => Xs i ω) r p η Δ Y)
      = (1 / (Fintype.card ι : ℝ)) * ∑ i, siteEffect η Δ Y (Xs i ω) := fun ω =>
    E_thetaStar p hr hp0 hp1 (X := fun i => Xs i ω) _ _
  have h2 : ∀ i, ∫ ω, siteEffect η Δ Y (Xs i ω) ∂P = ∫ s, siteEffect η Δ Y s ∂F := fun i => by
    rw [← (hX i).map_eq] at hτ ⊢
    exact (integral_map (hX i).measurable.aemeasurable hτ.aestronglyMeasurable).symm
  have h3 : ∀ i ∈ (univ : Finset ι), Integrable (fun ω => siteEffect η Δ Y (Xs i ω)) P :=
    fun i _ => (hX i).integrable_comp_of_integrable hτ
  simp only [h1]
  rw [integral_const_mul, integral_finsetSum _ h3]
  simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-! ### The rate `O_p(r^{−γ})` -/

section Rate

variable {Ω : Type*} [Fintype Ω]

/-- **Markov's inequality** for [a finite design](hyp:D): for [`t > 0`](hyp:ht),
[`P(|Y| ≥ t) ≤ E|Y|/t`](goal). -/
lemma Pr_abs_ge_le (D : FiniteDesign Ω) (Y : Ω → ℝ) {t : ℝ} (ht : 0 < t) :
    D.Pr (fun z => t ≤ |Y z|) ≤ D.E (fun z => |Y z|) / t := by
  rw [le_div_iff₀ ht, mul_comm]
  unfold FiniteDesign.Pr
  rw [← FiniteDesign.E_const_mul]
  refine FiniteDesign.E_mono D fun z => ?_
  unfold FiniteDesign.ind
  split_ifs with h
  · linarith
  · simp

/-- For [`r > 0`](hyp:hr), [`0 ≤ δ ≤ r/2`](hyp:hδ0,hδ) and [`γ ≥ 0`](hyp:hγ),
[`(r − δ)^{−γ} ≤ 2^γ r^{−γ}`](goal). -/
lemma rpow_sub_le (hr : 0 < r) (hδ : δ ≤ r / 2) (hγ : 0 ≤ γ) :
    (r - δ) ^ (-γ) ≤ 2 ^ γ * r ^ (-γ) := by
  have h1 : 0 < r / 2 := by linarith
  calc (r - δ) ^ (-γ) ≤ (r / 2) ^ (-γ) :=
        Real.rpow_le_rpow_of_nonpos h1 (by linarith) (by linarith)
    _ = 2 ^ γ * r ^ (-γ) := by
        rw [div_eq_mul_inv, Real.mul_rpow hr.le (by norm_num), Real.inv_rpow (by norm_num),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv, mul_comm]

/-- **Theorem 1, first claim, in the paper's units.** Under the hypotheses of
`abs_bias_thetaHat_le` with [`r > 0`](hyp:hr), [`γ ≥ 0`](hyp:hγ) and [an annulus within
`δ ≤ r/2`](hyp:hΔ,hδ), [`E|θ̂ − θ̂*| ≤ 2^{γ+1}c·r^{−γ}`](goal). -/
theorem abs_bias_le_rpow [Nonempty ι] (hr : 0 < r) (hγ : 0 ≤ γ) (hc : 0 ≤ c)
    (hY : PtSpillover Y c γ) (hB : BoundedResponse η Δ R Y c₀ M) (hX : ∀ i, X i ∈ R)
    (hΔ : ∀ t ∈ Δ, t ≤ δ) (hδ : δ ≤ r / 2) (hp0 : 0 < p) (hp1 : p < 1) :
    (flDesign ι p hp0.le hp1.le).E
        (fun ω => |thetaHat X r p η Δ Y ω - thetaInf X r p η Δ Y ω|)
      ≤ 2 * 2 ^ γ * c * r ^ (-γ) := by
  refine (abs_bias_thetaHat_le hr.le hc hY hB hX hΔ (by linarith) hp0 hp1).1.trans ?_
  have := rpow_sub_le (δ := δ) hr hδ hγ
  nlinarith

/-- **Theorem 1, first claim: `|θ̂ − θ̂*| = O_p(r^{−γ})`.** Under the hypotheses of
`abs_bias_le_rpow` and for [`K > 0`](hyp:hK),
[`P(|θ̂ − θ̂*| ≥ K·r^{−γ} | 𝒳ₙ) ≤ 2^{γ+1}c/K`](goal). The bound is the same for every `n` and every
configuration of proto-sites in the region. -/
theorem Pr_abs_thetaHat_sub_ge_le [Nonempty ι] (hr : 0 < r) (hγ : 0 ≤ γ) (hc : 0 ≤ c)
    (hY : PtSpillover Y c γ) (hB : BoundedResponse η Δ R Y c₀ M) (hX : ∀ i, X i ∈ R)
    (hΔ : ∀ t ∈ Δ, t ≤ δ) (hδ : δ ≤ r / 2) (hp0 : 0 < p) (hp1 : p < 1) {K : ℝ} (hK : 0 < K) :
    (flDesign ι p hp0.le hp1.le).Pr
        (fun ω => K * r ^ (-γ) ≤ |thetaHat X r p η Δ Y ω - thetaInf X r p η Δ Y ω|)
      ≤ 2 * 2 ^ γ * c / K := by
  have hrγ : 0 < r ^ (-γ) := Real.rpow_pos_of_pos hr _
  refine (Pr_abs_ge_le _ _ (mul_pos hK hrγ)).trans ?_
  rw [div_le_div_iff₀ (mul_pos hK hrγ) hK]
  have := abs_bias_le_rpow hr hγ hc hY hB hX hΔ hδ hp0 hp1
  nlinarith

end Rate

end Bias

end ExperimentLib.FaridaniLeung
