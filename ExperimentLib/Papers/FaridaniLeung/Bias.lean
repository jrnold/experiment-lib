/-
Faridani & Leung (arXiv 2609.08335 v1): the bias of `θ̂` (Theorem 1, first claim; eq. `Zbias`).

Conditional on the proto-sites, with the design of `Design.lean`. Units sit at positions
`ξ : U → E` with masses `η ≥ 0` (a finite `η`); outcomes `Y u T` are indexed by the set `T` of
treated proto-sites.

* `Spillover`: Assumption 1 for these units.
* `abs_thetaHat_sub_le`: for every draw, `|θ̂ − θ̂*| ≤ c(r − δ)^{−γ}·W`, where `δ ≥ sup Δ` and
  `W = n⁻¹ ∑ᵢ Mᵢ/ρᵢ (Dᵢ/p + (1 − Dᵢ)/(1 − p))`. The paper's eq. `Zbias` has `r^{−γ}`, which is
  false (`Witness.zbias_counterexample`): a treated site more than `r` from `Xᵢ` can be closer
  than `r` to a unit in `Xᵢ`'s annulus. `treated_agree` is the corrected geometric step.
* `E_wBound`: `E W = 2` exactly, so `E|θ̂ − θ̂*| ≤ 2c(r − δ)^{−γ}` (`abs_bias_thetaHat_le`) without
  the variance computation of the paper's proof.
* `abs_bias_le_rpow`: if `δ ≤ r/2`, then `(r − δ)^{−γ} ≤ 2^γ r^{−γ}`, so the bound is
  `2^{γ+1}c·r^{−γ}`, and `Pr_abs_thetaHat_sub_ge_le` (Markov) gives Theorem 1's
  `|θ̂ − θ̂*| = O_p(r_n^{−γ})` for any fixed `Δ`, since `sup Δ ≤ r_n/2` eventually.
-/
module

public import ExperimentLib.Papers.FaridaniLeung.Design

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.FaridaniLeung

/-! ### Bias of `θ̂` (Theorem 1, first claim; eq. `Zbias`) -/

section Bias

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [PseudoMetricSpace E]
variable {U : Type*} [Fintype U]

/-- The [annulus weight](goal) `η_u·1{‖ξ_u − Xᵢ‖ ∈ Δ}` of [unit `u`](hyp:u) around [proto-site
`i`](hyp:i), for [unit positions](hyp:ξ), [unit masses](hyp:η), [the annulus radii](hyp:Δ) and
[proto-site positions](hyp:X). -/
noncomputable def annW (ξ : U → E) (η : U → ℝ) (Δ : Set ℝ) (X : ι → E) (i : ι) (u : U) : ℝ :=
  Δ.indicator (fun _ => η u) (dist (ξ u) (X i))

/-- [`μ(Xᵢ, T)`](goal): the `η`-weighted mean of [the potential outcomes](hyp:Y) over the annulus
around [proto-site `i`](hyp:i) when [the proto-sites `T` are treated](hyp:T), with `0/0 = 0`, for
[unit positions](hyp:ξ), [masses](hyp:η), [annulus](hyp:Δ) and [proto-site positions](hyp:X).
Outcomes are indexed by treated *proto-sites*; an outcome of treated *points*
`S ↦ Y_x(S)` gives one by `T ↦ Y_x(X '' T)`. -/
noncomputable def annMean (ξ : U → E) (η : U → ℝ) (Δ : Set ℝ) (X : ι → E)
    (Y : U → Finset ι → ℝ) (i : ι) (T : Finset ι) : ℝ :=
  (∑ u, annW ξ η Δ X i u * Y u T) / ∑ u, annW ξ η Δ X i u

/-- [The site effect `τ(Xᵢ) = μ(Xᵢ, {Xᵢ}) − μ(Xᵢ, ∅)`](goal) for [the model](hyp:ξ,η,Δ,X,Y) and
[a proto-site](hyp:i). -/
noncomputable def tauSite (ξ : U → E) (η : U → ℝ) (Δ : Set ℝ) (X : ι → E)
    (Y : U → Finset ι → ℝ) (i : ι) : ℝ :=
  annMean ξ η Δ X Y i {i} - annMean ξ η Δ X Y i ∅

/-- [The treated proto-sites `𝐒`](goal): potential sites whose coin is heads, for
[positions](hyp:X), [the radius](hyp:r) and [a draw](hyp:ω). -/
noncomputable def treated (X : ι → E) (r : ℝ) (ω : Ranking ι × (ι → Bool)) : Finset ι :=
  univ.filter fun j => IsPotential X r ω.1 j ∧ ω.2 j = true

/-- The [Horvitz–Thompson estimator `θ̂ = n⁻¹ ∑ᵢ μ(Xᵢ, 𝐒) Mᵢ/ρᵢ (Dᵢ/p − (1 − Dᵢ)/(1 − p))`](goal)
for [positions](hyp:X), [the radius](hyp:r), [the treatment probability](hyp:p) and [the outcome
model](hyp:ξ,η,Δ,Y). -/
noncomputable def thetaHat (X : ι → E) (r p : ℝ) (ξ : U → E) (η : U → ℝ) (Δ : Set ℝ)
    (Y : U → Finset ι → ℝ) (ω : Ranking ι × (ι → Bool)) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) * ∑ i, mInd X r i ω.1 * nCount X r i *
    armW p (annMean ξ η Δ X Y i (treated X r ω)) (annMean ξ η Δ X Y i (treated X r ω)) (ω.2 i)

/-- The [bias weight `W = n⁻¹ ∑ᵢ Mᵢ/ρᵢ (Dᵢ/p + (1 − Dᵢ)/(1 − p))`](goal) for [positions](hyp:X),
[the radius](hyp:r) and [the treatment probability](hyp:p). -/
noncomputable def wBound (X : ι → E) (r p : ℝ) (ω : Ranking ι × (ι → Bool)) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) *
    ∑ i, mInd X r i ω.1 * nCount X r i * (if ω.2 i then 1 / p else 1 / (1 - p))

/-- **Assumption 1** (spillovers), for the finitely many units: for [unit positions](hyp:ξ),
[proto-site positions](hyp:X), [outcomes](hyp:Y) and [constants](hyp:c,γ), [if two treated sets
agree on the closed ball `B(ξ_u, s)`, unit `u`'s outcomes differ by at most `c·s^{−γ}`](goal). -/
def Spillover (ξ : U → E) (X : ι → E) (Y : U → Finset ι → ℝ) (c γ : ℝ) : Prop :=
  ∀ u (s : ℝ), 0 < s → ∀ T T' : Finset ι,
    (∀ j, dist (ξ u) (X j) ≤ s → (j ∈ T ↔ j ∈ T')) → |Y u T - Y u T'| ≤ c * s ^ (-γ)

variable {ξ : U → E} {η : U → ℝ} {Δ : Set ℝ} {X : ι → E} {Y : U → Finset ι → ℝ}
variable {r p c γ δ : ℝ}

omit [Fintype ι] [DecidableEq ι] in
lemma abs_annMean_sub_le (hη : ∀ u, 0 ≤ η u) {ε : ℝ} (hε : 0 ≤ ε) {i : ι} {T T' : Finset ι}
    (h : ∀ u, dist (ξ u) (X i) ∈ Δ → |Y u T - Y u T'| ≤ ε) :
    |annMean ξ η Δ X Y i T - annMean ξ η Δ X Y i T'| ≤ ε := by
  unfold annMean
  set w := annW ξ η Δ X i
  have hw0 : ∀ u, 0 ≤ w u := fun u => Set.indicator_nonneg (fun _ _ => hη u) _
  have hW0 : 0 ≤ ∑ u, w u := Finset.sum_nonneg fun u _ => hw0 u
  rw [← sub_div, ← Finset.sum_sub_distrib]
  rcases hW0.eq_or_lt with hW | hW
  · rw [← hW, div_zero, abs_zero]; exact hε
  · rw [abs_div, abs_of_pos hW, div_le_iff₀ hW]
    calc |∑ u, (w u * Y u T - w u * Y u T')|
        ≤ ∑ u, |w u * Y u T - w u * Y u T'| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u, ε * w u := Finset.sum_le_sum fun u _ => ?_
      _ = ε * ∑ u, w u := by rw [Finset.mul_sum]
    rw [← mul_sub, abs_mul, abs_of_nonneg (hw0 u)]
    by_cases hu : dist (ξ u) (X i) ∈ Δ
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (h u hu) (hw0 u)
    · have : w u = 0 := Set.indicator_of_notMem hu _
      rw [this]; simp

/-- **The corrected geometric step.** If [`i` is a potential site](hyp:hi) and [`x` is within
`δ` of `Xᵢ`](hyp:hx), then [on the ball `B(x, r − δ)` the treated set agrees with `{i}` (if `i` is
treated) or `∅`](goal). Other potential sites are more than `r` from `Xᵢ` but can be within `r`
of `x`, so the paper's radius `r` must shrink to `r − δ`. -/
lemma treated_agree {θ : Ranking ι} {z : ι → Bool} {i : ι} (hi : IsPotential X r θ i) {x : E}
    (hx : dist x (X i) ≤ δ) (j : ι) (hj : dist x (X j) ≤ r - δ) :
    j ∈ treated X r (θ, z) ↔ j ∈ (if z i then ({i} : Finset ι) else ∅) := by
  have hd : dist (X i) (X j) ≤ r := by
    have := dist_triangle (X i) x (X j)
    rw [dist_comm] at hx
    linarith
  by_cases hji : j = i
  · subst hji
    cases h : z j <;> simp [treated, hi, h]
  · have hnp : ¬ IsPotential X r θ j := fun hj' => not_isPotential_pair (Ne.symm hji) hd hi hj'
    cases h : z i <;> simp [treated, hnp, hji]

lemma abs_summand_sub_le (hc : 0 ≤ c) (hY : Spillover ξ X Y c γ) (hΔ : ∀ t ∈ Δ, t ≤ δ)
    (hδr : δ < r) (hη : ∀ u, 0 ≤ η u) (hp0 : 0 < p) (hp1 : p < 1)
    (ω : Ranking ι × (ι → Bool)) (i : ι) :
    |mInd X r i ω.1 * nCount X r i * armW p (annMean ξ η Δ X Y i (treated X r ω))
        (annMean ξ η Δ X Y i (treated X r ω)) (ω.2 i)
      - mInd X r i ω.1 * nCount X r i *
          armW p (annMean ξ η Δ X Y i {i}) (annMean ξ η Δ X Y i ∅) (ω.2 i)|
      ≤ c * (r - δ) ^ (-γ) *
          (mInd X r i ω.1 * nCount X r i * (if ω.2 i then 1 / p else 1 / (1 - p))) := by
  obtain ⟨θ, z⟩ := ω
  dsimp only
  have hε : 0 ≤ c * (r - δ) ^ (-γ) :=
    mul_nonneg hc (Real.rpow_nonneg (by linarith) _)
  by_cases hi : IsPotential X r θ i
  · have hm : mInd X r i θ = 1 := by simp [mInd, FiniteDesign.ind, hi]
    have hkey : |annMean ξ η Δ X Y i (treated X r (θ, z))
        - annMean ξ η Δ X Y i (if z i then {i} else ∅)| ≤ c * (r - δ) ^ (-γ) := by
      refine abs_annMean_sub_le hη hε fun u hu => ?_
      exact hY u (r - δ) (by linarith) _ _
        (treated_agree hi (hΔ _ hu) )
    have hN : (0 : ℝ) ≤ nCount X r i := Nat.cast_nonneg _
    rw [hm]
    rcases Bool.eq_false_or_eq_true (z i) with hz | hz
    · rw [hz] at hkey
      simp only [if_true] at hkey
      simp only [armW, hz, if_true, one_mul]
      rw [show (nCount X r i : ℝ) * (annMean ξ η Δ X Y i (treated X r (θ, z)) / p)
          - nCount X r i * (annMean ξ η Δ X Y i {i} / p)
          = (nCount X r i / p) * (annMean ξ η Δ X Y i (treated X r (θ, z))
            - annMean ξ η Δ X Y i {i}) by ring,
        abs_mul, abs_of_nonneg (div_nonneg hN hp0.le)]
      calc (nCount X r i : ℝ) / p * |annMean ξ η Δ X Y i (treated X r (θ, z))
            - annMean ξ η Δ X Y i {i}|
          ≤ nCount X r i / p * (c * (r - δ) ^ (-γ)) :=
            mul_le_mul_of_nonneg_left hkey (div_nonneg hN hp0.le)
        _ = _ := by ring
    · rw [hz] at hkey
      simp only [if_false, Bool.false_eq_true] at hkey
      simp only [armW, hz, if_false, Bool.false_eq_true, one_mul]
      have h1 : 0 < 1 - p := by linarith
      rw [show (nCount X r i : ℝ) * -(annMean ξ η Δ X Y i (treated X r (θ, z)) / (1 - p))
          - nCount X r i * -(annMean ξ η Δ X Y i ∅ / (1 - p))
          = -(nCount X r i / (1 - p)) * (annMean ξ η Δ X Y i (treated X r (θ, z))
            - annMean ξ η Δ X Y i ∅) by ring,
        abs_mul, abs_neg, abs_of_nonneg (div_nonneg hN h1.le)]
      calc (nCount X r i : ℝ) / (1 - p) * |annMean ξ η Δ X Y i (treated X r (θ, z))
            - annMean ξ η Δ X Y i ∅|
          ≤ nCount X r i / (1 - p) * (c * (r - δ) ^ (-γ)) :=
            mul_le_mul_of_nonneg_left hkey (div_nonneg hN h1.le)
        _ = _ := by ring
  · have hm : mInd X r i θ = 0 := by simp [mInd, FiniteDesign.ind, hi]
    simp [hm]

/-- **Bias bound, pointwise** (eq. `Zbias`, corrected). Under [Assumption 1](hyp:hY) with
[`c ≥ 0`](hyp:hc), [an annulus within radius `δ`](hyp:hΔ) [smaller than `r`](hyp:hδr), [nonnegative
unit masses](hyp:hη) and [`0 < p < 1`](hyp:hp0,hp1), [for every draw `|θ̂ − θ̂*| ≤ c (r − δ)^{−γ}·W`](goal),
where `θ̂*` uses `μ¹ᵢ = μ(Xᵢ, {Xᵢ})`, `μ⁰ᵢ = μ(Xᵢ, ∅)`. The paper has `r^{−γ}`; see
`FaridaniLeungWitness.zbias_counterexample`. -/
theorem abs_thetaHat_sub_le (hc : 0 ≤ c) (hY : Spillover ξ X Y c γ) (hΔ : ∀ t ∈ Δ, t ≤ δ)
    (hδr : δ < r) (hη : ∀ u, 0 ≤ η u) (hp0 : 0 < p) (hp1 : p < 1)
    (ω : Ranking ι × (ι → Bool)) :
    |thetaHat X r p ξ η Δ Y ω
        - thetaStar X r p (fun i => annMean ξ η Δ X Y i {i}) (fun i => annMean ξ η Δ X Y i ∅) ω|
      ≤ c * (r - δ) ^ (-γ) * wBound X r p ω := by
  unfold thetaHat thetaStar wBound wStar
  have hn : (0 : ℝ) ≤ 1 / (Fintype.card ι : ℝ) := by positivity
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hn, mul_left_comm,
    Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hn
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact abs_summand_sub_le hc hY hΔ hδr hη hp0 hp1 ω i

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

/-- **`E W = 2`.** For [nonempty](hyp:ι) proto-sites, [`r ≥ 0`](hyp:hr) and [`0 < p < 1`](hyp:hp0,hp1),
[the bias weight has mean exactly 2](goal): `1` from `Mᵢ/ρᵢ` times `2` from the coins. -/
theorem E_wBound [Nonempty ι] (hr : 0 ≤ r) (hp0 : 0 < p) (hp1 : p < 1) :
    (flDesign ι p hp0.le hp1.le).E (wBound X r p) = 2 := by
  unfold wBound
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  simp only [E_wBound_summand hr hp0 hp1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- **Bias bound** (Theorem 1, first claim, corrected). Under [Assumption 1](hyp:hY) with
[`c ≥ 0`](hyp:hc), [an annulus within radius `δ`](hyp:hΔ) [smaller than `r`](hyp:hδr), [nonnegative
unit masses](hyp:hη), [`r ≥ 0`](hyp:hr) and [`0 < p < 1`](hyp:hp0,hp1), [`E|θ̂ − θ̂*| ≤ 2c(r − δ)^{−γ}`
and hence `|E[θ̂ | 𝒳ₙ] − n⁻¹∑τ(Xᵢ)| ≤ 2c(r − δ)^{−γ}`](goal). -/
theorem abs_bias_thetaHat_le [Nonempty ι] (hr : 0 ≤ r) (hc : 0 ≤ c) (hY : Spillover ξ X Y c γ)
    (hΔ : ∀ t ∈ Δ, t ≤ δ) (hδr : δ < r) (hη : ∀ u, 0 ≤ η u) (hp0 : 0 < p) (hp1 : p < 1) :
    (flDesign ι p hp0.le hp1.le).E (fun ω => |thetaHat X r p ξ η Δ Y ω
        - thetaStar X r p (fun i => annMean ξ η Δ X Y i {i})
            (fun i => annMean ξ η Δ X Y i ∅) ω|) ≤ 2 * (c * (r - δ) ^ (-γ)) ∧
    |(flDesign ι p hp0.le hp1.le).E (thetaHat X r p ξ η Δ Y)
        - (1 / (Fintype.card ι : ℝ)) * ∑ i, tauSite ξ η Δ X Y i|
      ≤ 2 * (c * (r - δ) ^ (-γ)) := by
  have hE : (flDesign ι p hp0.le hp1.le).E (fun ω => |thetaHat X r p ξ η Δ Y ω
        - thetaStar X r p (fun i => annMean ξ η Δ X Y i {i})
            (fun i => annMean ξ η Δ X Y i ∅) ω|) ≤ 2 * (c * (r - δ) ^ (-γ)) := by
    calc _ ≤ (flDesign ι p hp0.le hp1.le).E (fun ω => c * (r - δ) ^ (-γ) * wBound X r p ω) :=
          FiniteDesign.E_mono _ fun ω => abs_thetaHat_sub_le hc hY hΔ hδr hη hp0 hp1 ω
      _ = 2 * (c * (r - δ) ^ (-γ)) := by
          rw [FiniteDesign.E_const_mul, E_wBound hr hp0 hp1]; ring
  refine ⟨hE, ?_⟩
  have hstar := E_thetaStar p hr hp0 hp1 (X := X) (fun i => annMean ξ η Δ X Y i {i})
    (fun i => annMean ξ η Δ X Y i ∅)
  unfold tauSite
  rw [← hstar, ← FiniteDesign.E_sub]
  exact (Statistics.DesignBased.abs_E_le_E _ fun ω => le_rfl).trans hE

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
`δ ≤ r/2`](hyp:hΔ,hδ0,hδ), [`E|θ̂ − θ̂*| ≤ 2^{γ+1}c·r^{−γ}`](goal). -/
theorem abs_bias_le_rpow [Nonempty ι] (hr : 0 < r) (hγ : 0 ≤ γ) (hc : 0 ≤ c)
    (hY : Spillover ξ X Y c γ) (hΔ : ∀ t ∈ Δ, t ≤ δ) (hδ : δ ≤ r / 2) (hη : ∀ u, 0 ≤ η u)
    (hp0 : 0 < p) (hp1 : p < 1) :
    (flDesign ι p hp0.le hp1.le).E (fun ω => |thetaHat X r p ξ η Δ Y ω
        - thetaStar X r p (fun i => annMean ξ η Δ X Y i {i})
            (fun i => annMean ξ η Δ X Y i ∅) ω|) ≤ 2 * 2 ^ γ * c * r ^ (-γ) := by
  refine (abs_bias_thetaHat_le hr.le hc hY hΔ (by linarith) hη hp0 hp1).1.trans ?_
  have := rpow_sub_le (δ := δ) hr hδ hγ
  nlinarith

/-- **Theorem 1, first claim: `|θ̂ − θ̂*| = O_p(r^{−γ})`.** Under the hypotheses of
`abs_bias_le_rpow` and for [`K > 0`](hyp:hK),
[`P(|θ̂ − θ̂*| ≥ K·r^{−γ}) ≤ 2^{γ+1}c/K`](goal), uniformly in `n` and the proto-sites. -/
theorem Pr_abs_thetaHat_sub_ge_le [Nonempty ι] (hr : 0 < r) (hγ : 0 ≤ γ) (hc : 0 ≤ c)
    (hY : Spillover ξ X Y c γ) (hΔ : ∀ t ∈ Δ, t ≤ δ) (hδ : δ ≤ r / 2) (hη : ∀ u, 0 ≤ η u)
    (hp0 : 0 < p) (hp1 : p < 1) {K : ℝ} (hK : 0 < K) :
    (flDesign ι p hp0.le hp1.le).Pr (fun ω => K * r ^ (-γ) ≤ |thetaHat X r p ξ η Δ Y ω
        - thetaStar X r p (fun i => annMean ξ η Δ X Y i {i})
            (fun i => annMean ξ η Δ X Y i ∅) ω|) ≤ 2 * 2 ^ γ * c / K := by
  have hrγ : 0 < r ^ (-γ) := Real.rpow_pos_of_pos hr _
  refine (Pr_abs_ge_le _ _ (mul_pos hK hrγ)).trans ?_
  rw [div_le_div_iff₀ (mul_pos hK hrγ) hK]
  have := abs_bias_le_rpow hr hγ hc hY hΔ hδ hη hp0 hp1
  nlinarith

end Rate

end Bias

end ExperimentLib.FaridaniLeung
