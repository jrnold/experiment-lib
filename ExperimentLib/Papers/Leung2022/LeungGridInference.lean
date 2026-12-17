module

public import ExperimentLib.Papers.Leung2022.LeungGridCLT
public import ExperimentLib.Papers.Leung2022.LeungVarEst

/-!
# Theorems 3 and 4 of Leung (2022) on the square grid

`expHat_clt` and `sigmaHat_consistent` are stated for an abstract family of watched clusters
and take as hypotheses steps that Leung proves from Assumptions 1 to 5: Step 1 of the proof of
Theorem 3 (the remainder is negligible), the dependency-degree bound, the uniform remainder
bound, the covariance-sum bound of Theorem 1, and non-degeneracy of the conditional-expectation
part. This file discharges all of them on Leung's grid design, so that the two theorems hold
under the paper's own assumptions:

* Assumption 1: outcomes bounded by `Y`;
* Assumption 2: units `ρ₀`-separated in the plane (sup metric);
* Assumption 3: `ψ : [0, ∞) → [0, ∞)` nonincreasing with `∑ s ψ(s) < ∞`, bounding interference
  at every radius `s ≥ 0`;
* Assumption 4: clusters are the grid squares of side `2rₙ`, each unit watching the clusters
  within `rₙ/2`, assigned by independent Bernoulli(`p`) draws, with `rₙ² ≍ n/mₙ`;
* Assumption 5: `liminf Var(√mₙ θ̂) > 0`;
* `mₙ → ∞` and `mₙ = o(n)`.

## Main definitions

* `ExperimentLib.Leung.extPsi`: extends a rate `ψ` on `[0, ∞)` to `ℝ` by a constant.

## Main results

* `ExperimentLib.Leung.expHat_clt_grid`: Theorem 3 on the grid.
* `ExperimentLib.Leung.sigmaHat_consistent_grid`: Theorem 4 on the grid.
* `ExperimentLib.Leung.eventually_sd_condZ_ge`: Assumption 5 for `Var(√m θ̂)` gives
  non-degeneracy of the conditional-expectation part once Step 1 holds (Minkowski).

## References

* [leung2022]
-/

@[expose] public section

open scoped BigOperators
open Finset Filter Topology
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Leung

/-! ### Extending `ψ` to negative radii -/

/-- The [extension of a rate `ψ` on `[0, ∞)`](goal) to all of `ℝ`: the constant
`max(ψ(0), 2Y)` on negative radii, where the neighborhood is empty and only the bound `2Y` of
Assumption 1 applies. -/
noncomputable def extPsi (ψ : ℝ → ℝ) (Y : ℝ) (s : ℝ) : ℝ :=
  if s < 0 then max (ψ 0) (2 * Y) else ψ s

lemma extPsi_of_nonneg (ψ : ℝ → ℝ) (Y : ℝ) {s : ℝ} (hs : 0 ≤ s) : extPsi ψ Y s = ψ s := by
  simp [extPsi, not_lt.mpr hs]

lemma extPsi_nonneg {ψ : ℝ → ℝ} (Y : ℝ) (hψ0 : ∀ s, 0 ≤ s → 0 ≤ ψ s) (s : ℝ) :
    0 ≤ extPsi ψ Y s := by
  unfold extPsi
  split_ifs
  · exact (hψ0 0 le_rfl).trans (le_max_left _ _)
  · exact hψ0 s (not_lt.mp ‹_›)

lemma extPsi_le {ψ : ℝ → ℝ} (Y : ℝ) (hanti : AntitoneOn ψ (Set.Ici 0)) (s : ℝ) :
    extPsi ψ Y s ≤ max (ψ 0) (2 * Y) := by
  unfold extPsi
  split_ifs with h
  · exact le_rfl
  · exact (hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (not_lt.mp h)) (not_lt.mp h)).trans
      (le_max_left _ _)

lemma extPsi_antitone {ψ : ℝ → ℝ} (Y : ℝ) (hanti : AntitoneOn ψ (Set.Ici 0)) :
    Antitone (extPsi ψ Y) := by
  intro a b hab
  by_cases hb : b < 0
  · have ha : a < 0 := lt_of_le_of_lt hab hb
    simp [extPsi, ha, hb]
  · rw [extPsi_of_nonneg ψ Y (not_lt.mp hb)]
    by_cases ha : a < 0
    · simp only [extPsi, ha, ite_true]
      exact (hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (not_lt.mp hb))
        (not_lt.mp hb)).trans (le_max_left _ _)
    · rw [extPsi_of_nonneg ψ Y (not_lt.mp ha)]
      exact hanti (Set.mem_Ici.mpr (not_lt.mp ha)) (Set.mem_Ici.mpr (not_lt.mp hb)) hab

/-- A nonincreasing nonnegative `ψ` on `[0, ∞)` with `∑ s ψ(s) < ∞` tends to `0`. -/
lemma tendsto_zero_of_summable_mul {ψ : ℝ → ℝ} (hψ0 : ∀ s, 0 ≤ s → 0 ≤ ψ s)
    (hanti : AntitoneOn ψ (Set.Ici 0)) (hsum : Summable fun s : ℕ => (s : ℝ) * ψ s) :
    Tendsto ψ atTop (𝓝 0) := by
  have hnat : Tendsto (fun s : ℕ => ψ s) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun s => hψ0 s (Nat.cast_nonneg s)) ?_
      hsum.tendsto_atTop_zero
    filter_upwards [eventually_ge_atTop 1] with s hs
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    nlinarith [hψ0 s (Nat.cast_nonneg s)]
  have hfl := hnat.comp tendsto_nat_floor_atTop (α := ℝ)
  refine squeeze_zero' ?_ ?_ hfl
  · filter_upwards [eventually_ge_atTop 0] with x hx using hψ0 x hx
  · filter_upwards [eventually_ge_atTop 0] with x hx
    exact hanti (Set.mem_Ici.mpr (Nat.cast_nonneg _)) (Set.mem_Ici.mpr hx) (Nat.floor_le hx)

/-! ### Finite-sample facts on the grid -/

section Fixed

variable {U : Type*} [Fintype U]

omit [Fintype U] in
/-- Units whose watched clusters meet are within `3r` of each other. -/
lemma dist_lt_of_not_disjoint_gridΓ [Fintype U] {r : ℝ} (hr : 0 < r) (pos : U → ℝ × ℝ)
    {i j : U} (h : ¬ Disjoint (gridΓ r pos i) (gridΓ r pos j)) :
    dist (pos i) (pos j) < 2 * (r / 2) + 2 * r := by
  obtain ⟨c, hci, hcj⟩ := Finset.not_disjoint_iff.mp h
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hci
  obtain ⟨y', hy', hyy⟩ := Finset.mem_image.mp hcj
  exact dist_lt_of_dep hr (pos i) (pos j) (pos y) (pos y') (Finset.mem_filter.mp hy).2
    (Finset.mem_filter.mp hy').2 (congrArg Subtype.val hyy).symm

/-- **The dependency degree on the grid.** At most `(6r/ρ₀ + 1)²` units share a watched cluster
with any unit. -/
theorem card_dep_gridΓ_le {ρ₀ : ℝ} (hρ : 0 < ρ₀) {r : ℝ} (hr : 0 < r) (pos : U → ℝ × ℝ)
    (hsep : ∀ i j, i ≠ j → ρ₀ ≤ dist (pos i) (pos j)) (i : U) :
    ((Finset.univ.filter fun j => ¬ Disjoint (gridΓ r pos i) (gridΓ r pos j)).card : ℝ)
      ≤ (2 * (3 * r) / ρ₀ + 1) ^ 2 := by
  classical
  refine le_trans ?_ (card_near_le hρ r hr pos hsep i)
  exact_mod_cast Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    dist_lt_of_not_disjoint_gridΓ hr pos (Finset.mem_filter.mp hj).2⟩

/-- **The uniform remainder bound on the grid.** `|Rᵢ| ≤ W₄ ψ(r/2)`. -/
theorem abs_remZ_grid_le {r : ℝ} (hr : 0 < r) (pos : U → ℝ × ℝ)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (μ : U → (U → Bool) → ℝ)
    (ψ : ℝ → ℝ) (hψ0 : ∀ s, 0 ≤ ψ s)
    (hψ : ∀ i (s : ℝ) (d d' : U → Bool), (∀ j ∈ ballU pos i s, d j = d' j) →
      |μ i d - μ i d'| ≤ ψ s) (i : U) (z : cells r pos → Bool) :
    |remZ p hp0 hp1 (gridClus r pos) (gridΓ r pos) μ i z|
      ≤ (1 / p ^ 4 + 1 / (1 - p) ^ 4) * ψ (r / 2) := by
  unfold remZ condZ
  refine (abs_sub_condAvg_le p hp0.le hp1.le (gridΓ r pos i) _
    ((1 / p ^ (gridΓ r pos i).card + 1 / (1 - p) ^ (gridΓ r pos i).card) * ψ (r / 2))
    (fun z z' h => expZ_var_le p hp0 hp1 (gridClus r pos) pos (gridΓ r pos) μ ψ hψ i (r / 2)
      (gridΓ r pos i) le_rfl (fun j hj => Finset.mem_image_of_mem _ hj) z z' h) z).trans ?_
  exact mul_le_mul_of_nonneg_right (weight_le_four p hp0 hp1 _ (card_gridΓ_le r hr pos i))
    (hψ0 _)

/-- **The covariance sum on the grid** (Theorem 1's variance bound before dividing by `n²`):
`∑ᵢ∑ⱼ |Cov(Zᵢ, Zⱼ)| ≤ n (2(W₄Y)² (6r/ρ₀+1)² + 2W₄²(2Y+Ψ₀) · 4(1/ρ₀+1)(2/ρ₀+1) Sψ)`. -/
theorem sum_abs_Cov_grid_le {ρ₀ : ℝ} (hρ : 0 < ρ₀) (r : ℝ) (hr : 0 < r) (pos : U → ℝ × ℝ)
    (hsep : ∀ i j, i ≠ j → ρ₀ ≤ dist (pos i) (pos j))
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (μ : U → (U → Bool) → ℝ) (Ymax : ℝ) (hY0 : 0 ≤ Ymax) (hY : ∀ k d, |μ k d| ≤ Ymax)
    (ψ : ℝ → ℝ) (Ψ₀ : ℝ) (hψ0 : ∀ s, 0 ≤ ψ s) (hψmax : ∀ s, ψ s ≤ Ψ₀) (hanti : Antitone ψ)
    (hψ : ∀ i (s : ℝ) (d d' : U → Bool), (∀ j ∈ ballU pos i s, d j = d' j) →
      |μ i d - μ i d'| ≤ ψ s)
    (Sψ : ℝ) (hS : ∀ N : ℕ, ∑ s ∈ Finset.range N, ((s : ℝ) + 1) * ψ (s / 6) ≤ Sψ) :
    let W := 1 / p ^ 4 + 1 / (1 - p) ^ 4
    ∑ i, ∑ j, |(design (C := cells r pos) p hp0.le hp1.le).Cov
        (expZ p (gridClus r pos) (gridΓ r pos) μ i) (expZ p (gridClus r pos) (gridΓ r pos) μ j)|
      ≤ (Fintype.card U : ℝ) * (2 * (W * Ymax) ^ 2 * (2 * (3 * r) / ρ₀ + 1) ^ 2
          + 2 * W ^ 2 * (2 * Ymax + Ψ₀) * (4 * (1 / ρ₀ + 1) * (2 / ρ₀ + 1) * Sψ)) := by
  intro W
  classical
  have hΨ : 0 ≤ Ψ₀ := (hψ0 0).trans (hψmax 0)
  have hW0 : 0 ≤ W := by
    have : (0 : ℝ) < p ^ 4 := pow_pos hp0 _
    have : (0 : ℝ) < (1 - p) ^ 4 := pow_pos (by linarith) _
    positivity
  have hK : 0 ≤ 2 * W ^ 2 * (2 * Ymax + Ψ₀) := by positivity
  refine (sum_abs_Cov_expZ_le p hp0 hp1 (gridClus r pos) pos (r / 2) (2 * r) (gridΓ r pos)
    (fun i => le_rfl) (card_gridΓ_le r hr pos) (gridClus_diam r hr pos) μ Ymax hY0 hY ψ Ψ₀
    hψ0 hψmax hψ).trans ?_
  have hrow : ∀ i, (∑ j, (if dist (pos i) (pos j) < 2 * (r / 2) + 2 * r
      then 2 * (W * Ymax) ^ 2
      else 2 * W ^ 2 * (2 * Ymax + Ψ₀) * ψ ((dist (pos i) (pos j) - 2 * r) / 2)))
      ≤ 2 * (W * Ymax) ^ 2 * (2 * (3 * r) / ρ₀ + 1) ^ 2
        + 2 * W ^ 2 * (2 * Ymax + Ψ₀) * (4 * (1 / ρ₀ + 1) * (2 / ρ₀ + 1) * Sψ) := by
    intro i
    rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have h0 : 0 ≤ 2 * (W * Ymax) ^ 2 := by positivity
    refine add_le_add ?_ ?_
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (card_near_le hρ r hr pos hsep i) h0
    · exact mul_le_mul_of_nonneg_left (far_sum_le hρ r pos hsep ψ hψ0 hanti Sψ hS i) hK
  calc ∑ i, ∑ j, _ ≤ ∑ _i : U, (2 * (W * Ymax) ^ 2 * (2 * (3 * r) / ρ₀ + 1) ^ 2
        + 2 * W ^ 2 * (2 * Ymax + Ψ₀) * (4 * (1 / ρ₀ + 1) * (2 / ρ₀ + 1) * Sψ)) :=
        Finset.sum_le_sum fun i _ => hrow i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Fixed

/-! ### Sequences -/

/-- A sequence bounded by `K bₙ` for all large `n`, and by some multiple of `bₙ` at every `n`,
is bounded by a single multiple of `bₙ` at every `n`. -/
lemma exists_const_bound {a b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) (K : ℝ)
    (hK : ∀ᶠ n in atTop, a n ≤ K * b n) (L : ℕ → ℝ) (hL : ∀ n, a n ≤ L n * b n) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ n, a n ≤ K' * b n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hK
  set S := ∑ k ∈ Finset.range N, max (L k) 0
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => le_max_right _ _
  refine ⟨max K 0 + S, by positivity, fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · have h1 : max (L n) 0 ≤ S :=
      Finset.single_le_sum (f := fun k => max (L k) 0) (fun k _ => le_max_right _ _)
        (Finset.mem_range.mpr hn)
    calc a n ≤ L n * b n := hL n
      _ ≤ max (L n) 0 * b n := mul_le_mul_of_nonneg_right (le_max_left _ _) (hb n)
      _ ≤ (max K 0 + S) * b n :=
          mul_le_mul_of_nonneg_right (by linarith [le_max_right K 0]) (hb n)
  · calc a n ≤ K * b n := hN n hn
      _ ≤ max K 0 * b n := mul_le_mul_of_nonneg_right (le_max_left _ _) (hb n)
      _ ≤ (max K 0 + S) * b n := mul_le_mul_of_nonneg_right (by linarith) (hb n)

/-- `rₙ → ∞` when `rₙ² ≥ c₁ n/Mₙ` eventually and `Mₙ = o(n)`. -/
lemma tendsto_r_atTop {r M : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hMpos : ∀ n, 0 < M n)
    (hMo : Tendsto (fun n => M n / n) atTop (𝓝 0)) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hr2 : ∀ᶠ n in atTop, c₁ * n / M n ≤ r n ^ 2) : Tendsto r atTop atTop := by
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < M n / n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact div_pos (hMpos n) this
  have hinv : Tendsto (fun n => (M n / n)⁻¹) atTop atTop :=
    (tendsto_nhdsWithin_iff.mpr ⟨hMo, hpos⟩).inv_tendsto_nhdsGT_zero
  have hsq : Tendsto (fun n => r n ^ 2) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hinv.const_mul_atTop hc₁)
    filter_upwards [hr2] with n hn
    rw [inv_div]; rw [mul_div_assoc] at hn; exact hn
  refine (Real.tendsto_sqrt_atTop.comp hsq).congr fun n => ?_
  simp [Real.sqrt_sq (hr n).le]

/-- **Non-degeneracy transfers to the conditional-expectation part.** If
`sd(A + B) ≥ σmin > 0` for all large `n` and `Var B → 0`, then `sd(A) ≥ σmin/2` for all
large `n` (Minkowski, `sqrt_var_add_le`). -/
lemma eventually_sd_ge_of_add {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
    (D : ∀ n, FiniteDesign (Ω n)) (A B : ∀ n, Ω n → ℝ) {σmin : ℝ} (hσmin : 0 < σmin)
    (hσ : ∀ᶠ n in atTop, σmin ≤ Real.sqrt ((D n).Var (fun z => A n z + B n z)))
    (hB : Tendsto (fun n => (D n).Var (B n)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, σmin / 2 ≤ Real.sqrt ((D n).Var (A n)) := by
  have hsB : Tendsto (fun n => Real.sqrt ((D n).Var (B n))) atTop (𝓝 0) := by
    simpa using hB.sqrt
  filter_upwards [hσ, hsB.eventually (gt_mem_nhds (half_pos hσmin))] with n h1 h2
  have := sqrt_var_add_le (D n) (A n) (B n)
  linarith

open MeasureTheory ProbabilityTheory in
/-- **Assumption 5 gives the CLT's non-degeneracy hypothesis.** With `kₙ = √Mₙ/n`, if
`sd(√Mₙ θ̂) ≥ σmin > 0` for all large `n` (Leung's `liminf σₙ² > 0`) and the remainder is
negligible, `Var(kₙ ∑ Rᵢ) → 0`, then `sd(kₙ ∑ Xᵢ) ≥ σmin/2` for all large `n`. -/
theorem eventually_sd_condZ_ge {U C : ℕ → Type*} [∀ n, Fintype (U n)]
    [∀ n, Fintype (C n)] [∀ n, DecidableEq (C n)]
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (clus : ∀ n, U n → C n) (Γ : ∀ n, U n → Finset (C n)) (μ : ∀ n, U n → (U n → Bool) → ℝ)
    (hcard : ∀ n, Fintype.card (U n) = n) (M : ℕ → ℝ) {σmin : ℝ} (hσmin : 0 < σmin)
    (hσ : ∀ᶠ n in atTop, σmin ≤ Real.sqrt ((design (C := C n) p hp0.le hp1.le).Var
      (fun z => Real.sqrt (M n) * expHat p (clus n) (Γ n) (μ n) z)))
    (hstep1 : Tendsto (fun n => (design (C := C n) p hp0.le hp1.le).Var
      (fun z => Real.sqrt (M n) / n * ∑ i, remZ p hp0 hp1 (clus n) (Γ n) (μ n) i z))
      atTop (𝓝 0)) :
    ∀ᶠ n in atTop, σmin / 2 ≤ Real.sqrt ((design (C := C n) p hp0.le hp1.le).Var
      (fun z => Real.sqrt (M n) / n * ∑ i, condZ p hp0 hp1 (clus n) (Γ n) (μ n) i z)) := by
  refine eventually_sd_ge_of_add (fun n => design (C := C n) p hp0.le hp1.le)
    (fun n z => Real.sqrt (M n) / n * ∑ i, condZ p hp0 hp1 (clus n) (Γ n) (μ n) i z)
    (fun n z => Real.sqrt (M n) / n * ∑ i, remZ p hp0 hp1 (clus n) (Γ n) (μ n) i z)
    hσmin ?_ hstep1
  refine hσ.mono fun n hn => ?_
  convert hn using 4 with z
  simp only [remZ, expHat, expZ, hcard, Finset.sum_sub_distrib]
  ring

/-! ### Theorems 3 and 4 on the grid -/

section Grid

variable {U : ℕ → Type*} [∀ n, Fintype (U n)]
  (pos : ∀ n, U n → ℝ × ℝ) (hcard : ∀ n, Fintype.card (U n) = n)
  {ρ₀ : ℝ} (hρ : 0 < ρ₀) (hsep : ∀ n i j, i ≠ j → ρ₀ ≤ dist (pos n i) (pos n j))
  (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
  (μ : ∀ n, U n → (U n → Bool) → ℝ) (Y : ℝ) (hY0 : 0 ≤ Y) (hY : ∀ n k d, |μ n k d| ≤ Y)
  (ψ : ℝ → ℝ) (hψ0 : ∀ s, 0 ≤ s → 0 ≤ ψ s) (hanti : AntitoneOn ψ (Set.Ici 0))
  (hsum : Summable fun s : ℕ => (s : ℝ) * ψ s)
  (hψ : ∀ n i (s : ℝ), 0 ≤ s → ∀ d d' : U n → Bool,
    (∀ j ∈ ballU (pos n) i s, d j = d' j) → |μ n i d - μ n i d'| ≤ ψ s)
  (r M : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hMpos : ∀ n, 0 < M n)
  (hMo : Tendsto (fun n => M n / n) atTop (𝓝 0))
  (c c₁ : ℝ) (hc₁ : 0 < c₁)
  (hr2 : ∀ᶠ n in atTop, c₁ * n / M n ≤ r n ^ 2 ∧ r n ^ 2 ≤ c * n / M n)

include hY hψ in
/-- Assumption 3 for the extended rate at every real radius. -/
lemma extPsi_bound (n : ℕ) (i : U n) (s : ℝ) (d d' : U n → Bool)
    (h : ∀ j ∈ ballU (pos n) i s, d j = d' j) :
    |μ n i d - μ n i d'| ≤ extPsi ψ Y s := by
  by_cases hs : s < 0
  · simp only [extPsi, hs, ite_true]
    have := abs_sub (μ n i d) (μ n i d')
    linarith [hY n i d, hY n i d', le_max_right (ψ 0) (2 * Y)]
  · rw [extPsi_of_nonneg ψ Y (not_lt.mp hs)]
    exact hψ n i s (not_lt.mp hs) d d' h

include hψ0 hanti hsum in
/-- The partial-sum constant of `expHat_bias_var_le` for the extended rate. -/
lemma extPsi_partial_sum_le (N : ℕ) :
    ∑ s ∈ Finset.range N, ((s : ℝ) + 1) * extPsi ψ Y (s / 6)
      ≤ 36 * (2 * ∑' s : ℕ, (s : ℝ) * extPsi ψ Y s + extPsi ψ Y 0) := by
  refine partial_sum_le_of_summable _ (extPsi_nonneg Y hψ0) (extPsi_antitone Y hanti)
    (hsum.congr fun s => ?_) N
  rw [extPsi_of_nonneg ψ Y (Nat.cast_nonneg s)]

include hMo in
/-- `Mₙ ≤ n` for all large `n`. -/
lemma eventually_M_le : ∀ᶠ n : ℕ in atTop, M n ≤ n := by
  filter_upwards [hMo.eventually (gt_mem_nhds one_pos), eventually_ge_atTop 1] with n h1 hn
  have : (0 : ℝ) < n := by exact_mod_cast hn
  exact ((div_lt_one this).mp h1).le

include hsep hρ hr hMpos hMo hr2 hcard in
/-- **The dependency degree, uniformly in `n`:** at most `c' n/Mₙ` units share a watched
cluster with any unit. -/
theorem exists_card_dep_le :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ n (i : U n),
      ((Finset.univ.filter fun j => ¬ Disjoint (gridΓ (r n) (pos n) i)
        (gridΓ (r n) (pos n) j)).card : ℝ) ≤ c' * n / M n := by
  classical
  set f : ∀ n, U n → ℝ := fun n i => ((Finset.univ.filter fun j => ¬ Disjoint
    (gridΓ (r n) (pos n) i) (gridΓ (r n) (pos n) j)).card : ℝ) with hf
  set a : ℕ → ℝ := fun n => ⨆ i : U n, f n i
  have ha : ∀ n (i : U n), f n i ≤ a n := fun n i =>
    le_ciSup (f := f n) (Set.finite_range _).bddAbove i
  have hcardle : ∀ n (i : U n), ((Finset.univ.filter fun j => ¬ Disjoint
      (gridΓ (r n) (pos n) i) (gridΓ (r n) (pos n) j)).card : ℝ) ≤ n := fun n i => by
    have h := Finset.card_filter_le (Finset.univ : Finset (U n)) fun j =>
      ¬ Disjoint (gridΓ (r n) (pos n) i) (gridΓ (r n) (pos n) j)
    rw [Finset.card_univ, hcard] at h
    exact_mod_cast h
  have hb : ∀ n : ℕ, 0 ≤ (n : ℝ) / M n := fun n => div_nonneg (Nat.cast_nonneg n) (hMpos n).le
  have hK : ∀ᶠ n in atTop, a n ≤ (72 * c / ρ₀ ^ 2 + 2) * ((n : ℝ) / M n) := by
    filter_upwards [hr2, eventually_M_le M hMo, eventually_ge_atTop 1] with n hn hMn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hM := hMpos n
    have h1 : (1 : ℝ) ≤ n / M n := (one_le_div hM).mpr hMn
    have : Nonempty (U n) := Fintype.card_pos_iff.mp (by rw [hcard]; omega)
    refine ciSup_le fun i => (card_dep_gridΓ_le hρ (hr n) (pos n) (hsep n) i).trans ?_
    have hsq : (2 * (3 * r n) / ρ₀ + 1) ^ 2 ≤ 72 * r n ^ 2 / ρ₀ ^ 2 + 2 := by
      have := sq_nonneg (6 * r n / ρ₀ - 1)
      have e : (2 * (3 * r n) / ρ₀ + 1) ^ 2
          = (6 * r n / ρ₀) ^ 2 + 2 * (6 * r n / ρ₀) + 1 := by ring
      have e2 : 72 * r n ^ 2 / ρ₀ ^ 2 = 2 * (6 * r n / ρ₀) ^ 2 := by field_simp; ring
      nlinarith
    have hr2' : 72 * r n ^ 2 / ρ₀ ^ 2 ≤ 72 * c / ρ₀ ^ 2 * (n / M n) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : r n ^ 2 ≤ c * (n / M n) := by rw [← mul_div_assoc]; exact hn.2
      nlinarith [sq_nonneg ρ₀]
    nlinarith
  have hL : ∀ n, a n ≤ M n * ((n : ℝ) / M n) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : IsEmpty (U 0) := Fintype.card_eq_zero_iff.mp (hcard 0)
      simp [a]
    · have hM0 := (hMpos n).ne'
      have : (M n) * ((n : ℝ) / M n) = n := by field_simp
      rw [this]
      have : Nonempty (U n) := Fintype.card_pos_iff.mp (by rw [hcard]; omega)
      exact ciSup_le fun i => hcardle n i
  obtain ⟨c', hc', hbound⟩ := exists_const_bound hb _ hK _ hL
  exact ⟨c', hc', fun n i => (ha n i).trans ((hbound n).trans (le_of_eq (by ring)))⟩

include hcard hsep hρ hY hψ0 hanti hsum hψ hr hMpos hMo hr2 hc₁ in
/-- **Step 1 of Theorem 3 on the grid:** `Var((√Mₙ/n) ∑ Rᵢ) → 0`. -/
theorem tendsto_var_remZ_grid :
    Tendsto (fun n => (design (C := cells (r n) (pos n)) p hp0.le hp1.le).Var
      (fun z => Real.sqrt (M n) / n *
        ∑ i, remZ p hp0 hp1 (gridClus (r n) (pos n)) (gridΓ (r n) (pos n)) (μ n) i z))
      atTop (𝓝 0) := by
  set ψ' := extPsi ψ Y
  set Ψ₀ := max (ψ 0) (2 * Y)
  set Sψ := 36 * (2 * ∑' s : ℕ, (s : ℝ) * ψ' s + ψ' 0)
  set W := 1 / p ^ 4 + 1 / (1 - p) ^ 4
  set K := 6 * W ^ 2 * Ψ₀ * (4 * (1 / ρ₀ + 1) * (2 / ρ₀ + 1) * Sψ)
  have hrinf := tendsto_r_atTop hr hMpos hMo hc₁ (hr2.mono fun n h => h.1)
  have hψr : Tendsto (fun n => ψ' (r n / 2)) atTop (𝓝 0) := by
    have h := (tendsto_zero_of_summable_mul hψ0 hanti hsum).comp
      (hrinf.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    refine h.congr fun n => ?_
    simp only [Function.comp, ψ', extPsi_of_nonneg ψ Y (by linarith [hr n] : 0 ≤ r n / 2)]
  have hlim : Tendsto (fun n => 2 * W ^ 2 * (72 * c / ρ₀ ^ 2 + 2) * ψ' (r n / 2) ^ 2
      + M n / n * K) atTop (𝓝 0) := by
    have := ((hψr.pow 2).const_mul (2 * W ^ 2 * (72 * c / ρ₀ ^ 2 + 2))).add (hMo.mul_const K)
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun n => FiniteDesign.E_nonneg _ fun _ =>
    sq_nonneg _) ?_ hlim
  filter_upwards [hr2, eventually_M_le M hMo] with n hn hMn
  have h1 := var_sum_remZ_grid_le hρ (r n) (hr n) (pos n) (hsep n) p hp0 hp1 (μ n) ψ' Ψ₀
    (extPsi_nonneg Y hψ0) (extPsi_le Y hanti) (extPsi_antitone Y hanti)
    (extPsi_bound pos μ Y hY ψ hψ n) Sψ
    (extPsi_partial_sum_le Y ψ hψ0 hanti hsum) (Real.sqrt (M n) / n)
  rw [hcard] at h1
  exact h1.trans (var_sum_remZ_bound_le hρ (hMpos n) hMn hn.2)

include hcard hsep hρ hY0 hY hψ0 hanti hsum hψ hr hMpos hMo hr2 hc₁ in
/-- **Theorem 3 (Leung 2022) on the grid.** Let [units be `ρ₀`-separated in the
plane](hyp:hρ,hsep) ([`n` of them at stage `n`](hyp:hcard)), [outcomes bounded by
`Y`](hyp:hY0,hY), and [Assumption 3 hold with a nonincreasing `ψ ≥ 0` on `[0, ∞)` and
`∑ s ψ(s) < ∞`](hyp:hψ0,hanti,hsum,hψ). Cluster by the grid squares of side `2rₙ` and let each
unit watch the clusters within `rₙ/2` ([`p ∈ (0,1)`](hyp:hp0,hp1)). Suppose [`Mₙ → ∞`, `Mₙ > 0`
and `Mₙ = o(n)`](hyp:hM,hMpos,hMo), [`rₙ > 0`](hyp:hr) and [`c₁ n/Mₙ ≤ rₙ² ≤ c n/Mₙ` for all
large `n`](hyp:hc₁,hr2) (Leung's `rₙ = Rₙ/√mₙ` with `Rₙ ≍ √n`), and [Assumption 5,
`sd(√Mₙ θ̂) ≥ σmin > 0` for all large `n`](hyp:hσmin,hσ). Then
`√Mₙ (θ̂ − E θ̂)/sd(√Mₙ θ̂) ⇒ N(0, 1)`. -/
theorem expHat_clt_grid (hM : Tendsto M atTop atTop) (σmin : ℝ) (hσmin : 0 < σmin)
    (hσ : ∀ᶠ n in atTop, σmin ≤ Real.sqrt
      ((design (C := cells (r n) (pos n)) p hp0.le hp1.le).Var (fun z =>
        Real.sqrt (M n) * expHat p (gridClus (r n) (pos n)) (gridΓ (r n) (pos n)) (μ n) z))) :
    ∀ x : ℝ, Tendsto (fun n => (design (C := cells (r n) (pos n)) p hp0.le hp1.le).Pr
      (fun z => Real.sqrt (M n) *
        (expHat p (gridClus (r n) (pos n)) (gridΓ (r n) (pos n)) (μ n) z
          - (design (C := cells (r n) (pos n)) p hp0.le hp1.le).E
              (expHat p (gridClus (r n) (pos n)) (gridΓ (r n) (pos n)) (μ n)))
        / Real.sqrt ((design (C := cells (r n) (pos n)) p hp0.le hp1.le).Var
            (fun z => Real.sqrt (M n) *
              expHat p (gridClus (r n) (pos n)) (gridΓ (r n) (pos n)) (μ n) z)) ≤ x))
      atTop (𝓝 (ProbabilityTheory.stdNormalCDF x)) := by
  have hstep1 := tendsto_var_remZ_grid pos hcard hρ hsep p hp0 hp1 μ Y hY ψ hψ0 hanti hsum
    hψ r M hr hMpos hMo c c₁ hc₁ hr2
  obtain ⟨c', hc', hdeg⟩ := exists_card_dep_le pos hcard hρ hsep r M hr hMpos hMo c c₁ hr2
  exact expHat_clt p hp0 hp1 (fun n => gridClus (r n) (pos n)) (fun n => gridΓ (r n) (pos n))
    μ hcard (fun n i => Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [dist_self]; linarith [hr n]⟩))
    (fun n i => card_gridΓ_le (r n) (hr n) (pos n) i) Y hY0 hY M hM hMpos c' hc' hdeg
    (σmin / 2) (half_pos hσmin)
    (eventually_sd_condZ_ge p hp0 hp1 _ _ μ hcard M hσmin hσ hstep1) hstep1

include hcard hsep hρ hY0 hY hψ0 hanti hsum hψ hr hMpos hMo hr2 hc₁ in
/-- **Theorem 4 (Leung 2022) on the grid.** Under the hypotheses of `expHat_clt_grid`, the
variance estimator `σ̂²` with `Aᵢⱼ = 1[Γᵢ ∩ Γⱼ ≠ ∅]` satisfies `(σ̂² − Rₙ)/σₙ² → 1` in
probability, where `σₙ² = Var(√Mₙ θ̂)`. -/
theorem sigmaHat_consistent_grid (hM : Tendsto M atTop atTop) (σmin : ℝ) (hσmin : 0 < σmin)
    (hσ : ∀ᶠ n in atTop, σmin ≤ Real.sqrt
      ((design (C := cells (r n) (pos n)) p hp0.le hp1.le).Var (fun z =>
        Real.sqrt (M n) * expHat p (gridClus (r n) (pos n)) (gridΓ (r n) (pos n)) (μ n) z)))
    (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n => (design (C := cells (r n) (pos n)) p hp0.le hp1.le).Pr (fun z =>
      η ≤ |(sigmaHat p (gridClus (r n) (pos n)) (gridΓ (r n) (pos n)) (μ n) (M n) z
            - biasR p hp0 hp1 (gridClus (r n) (pos n)) (gridΓ (r n) (pos n)) (μ n) (M n))
          / (design (C := cells (r n) (pos n)) p hp0.le hp1.le).Var (fun z => Real.sqrt (M n) *
              expHat p (gridClus (r n) (pos n)) (gridΓ (r n) (pos n)) (μ n) z) - 1|))
      atTop (𝓝 0) := by
  classical
  have hstep1 := tendsto_var_remZ_grid pos hcard hρ hsep p hp0 hp1 μ Y hY ψ hψ0 hanti hsum
    hψ r M hr hMpos hMo c c₁ hc₁ hr2
  obtain ⟨c', hc', hdeg⟩ := exists_card_dep_le pos hcard hρ hsep r M hr hMpos hMo c c₁ hr2
  set ψ' := extPsi ψ Y
  set Ψ₀ := max (ψ 0) (2 * Y)
  set Sψ := 36 * (2 * ∑' s : ℕ, (s : ℝ) * ψ' s + ψ' 0)
  set W := 1 / p ^ 4 + 1 / (1 - p) ^ 4
  have hW0 : 0 ≤ W := by
    have : (0 : ℝ) < p ^ 4 := pow_pos hp0 _
    have : (0 : ℝ) < (1 - p) ^ 4 := pow_pos (by linarith) _
    positivity
  have hΨ : 0 ≤ Ψ₀ := (extPsi_nonneg Y hψ0 (-1)).trans (extPsi_le Y hanti (-1))
  -- the remainder bound
  have hrinf := tendsto_r_atTop hr hMpos hMo hc₁ (hr2.mono fun n h => h.1)
  have hψr : Tendsto (fun n => W * ψ' (r n / 2)) atTop (𝓝 0) := by
    have h := (tendsto_zero_of_summable_mul hψ0 hanti hsum).comp
      (hrinf.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    simpa using (h.const_mul W).congr fun n => by
      simp only [Function.comp, ψ', extPsi_of_nonneg ψ Y (by linarith [hr n] : 0 ≤ r n / 2)]
  -- the covariance-sum bound
  set A := 2 * (W * Y) ^ 2
  set B := 2 * W ^ 2 * (2 * Y + Ψ₀) * (4 * (1 / ρ₀ + 1) * (2 / ρ₀ + 1) * Sψ)
  have hA : 0 ≤ A := by positivity
  have hS0 : 0 ≤ Sψ := (extPsi_partial_sum_le Y ψ hψ0 hanti hsum 1).trans' (by
    simp [extPsi_nonneg Y hψ0 0])
  have hB : 0 ≤ B := by positivity
  have hb : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ 2 / M n := fun n => div_nonneg (sq_nonneg _) (hMpos n).le
  set a : ℕ → ℝ := fun n => ∑ i, ∑ j, |(design (C := cells (r n) (pos n)) p hp0.le hp1.le).Cov
      (expZ p (gridClus (r n) (pos n)) (gridΓ (r n) (pos n)) (μ n) i)
      (expZ p (gridClus (r n) (pos n)) (gridΓ (r n) (pos n)) (μ n) j)|
  have hK : ∀ᶠ n in atTop, a n ≤ (72 * A * c / ρ₀ ^ 2 + 2 * A + B) * ((n : ℝ) ^ 2 / M n) := by
    filter_upwards [hr2, eventually_M_le M hMo, eventually_ge_atTop 1] with n hn hMn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have h1 := sum_abs_Cov_grid_le hρ (r n) (hr n) (pos n) (hsep n) p hp0 hp1 (μ n) Y hY0
      (hY n) ψ' Ψ₀ (extPsi_nonneg Y hψ0) (extPsi_le Y hanti) (extPsi_antitone Y hanti)
      (extPsi_bound pos μ Y hY ψ hψ n) Sψ
      (extPsi_partial_sum_le Y ψ hψ0 hanti hsum)
    rw [hcard] at h1
    have h2 := rate_of_bound hρ (hMpos n) hMn hA hB hn.2
    refine h1.trans ?_
    have e : (n : ℝ) * (A * (2 * (3 * r n) / ρ₀ + 1) ^ 2 + B)
        = (n : ℝ) ^ 2 * ((1 / n) * (A * (2 * (3 * r n) / ρ₀ + 1) ^ 2 + B)) := by
      field_simp
    rw [e]
    calc (n : ℝ) ^ 2 * ((1 / n) * (A * (2 * (3 * r n) / ρ₀ + 1) ^ 2 + B))
        ≤ (n : ℝ) ^ 2 * ((72 * A * c / ρ₀ ^ 2 + 2 * A + B) / M n) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = _ := by ring
  have hL : ∀ n, a n ≤ A * M n * ((n : ℝ) ^ 2 / M n) := by
    intro n
    have hZ : ∀ i z, |expZ p (gridClus (r n) (pos n)) (gridΓ (r n) (pos n)) (μ n) i z|
        ≤ W * Y := fun i z => by
      unfold expZ; rw [abs_mul]
      exact mul_le_mul ((abs_weight_le p hp0 hp1 _ z).trans
        (weight_le_four p hp0 hp1 _ (card_gridΓ_le (r n) (hr n) (pos n) i))) (hY n i _)
        (abs_nonneg _) hW0
    have hpair : ∀ i j, |(design (C := cells (r n) (pos n)) p hp0.le hp1.le).Cov
        (expZ p (gridClus (r n) (pos n)) (gridΓ (r n) (pos n)) (μ n) i)
        (expZ p (gridClus (r n) (pos n)) (gridΓ (r n) (pos n)) (μ n) j)| ≤ A := fun i j => by
      have := abs_Cov_le_of_bound (C := cells (r n) (pos n)) p hp0.le hp1.le _ _ _ _
        (hZ i) (hZ j)
      simp only [A]; linarith [show 2 * (W * Y) * (W * Y) = 2 * (W * Y) ^ 2 by ring]
    calc _ ≤ ∑ _i : U n, ∑ _j : U n, A :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
      _ = A * M n * ((n : ℝ) ^ 2 / M n) := by
          simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
          have := hMpos n
          field_simp
  obtain ⟨V, hV0, hV⟩ := exists_const_bound hb _ hK _ hL
  refine sigmaHat_consistent p hp0 hp1 (fun n => gridClus (r n) (pos n))
    (fun n => gridΓ (r n) (pos n)) μ hcard (fun n i => card_gridΓ_le (r n) (hr n) (pos n) i)
    Y hY0 hY M hM hMpos c' hc' (fun n i => ?_) (σmin / 2) (half_pos hσmin)
    (eventually_sd_condZ_ge p hp0 hp1 _ _ μ hcard M hσmin hσ hstep1) hstep1
    (fun n => W * ψ' (r n / 2)) (fun n => mul_nonneg hW0 (extPsi_nonneg Y hψ0 _)) hψr
    (fun n i z => abs_remZ_grid_le (hr n) (pos n) p hp0 hp1 (μ n) ψ'
      (extPsi_nonneg Y hψ0) (extPsi_bound pos μ Y hY ψ hψ n) i z)
    V hV0 (fun n => (hV n).trans (le_of_eq (by ring))) η hη
  refine le_trans (le_of_eq ?_) (hdeg n i)
  simp only [depA]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
    mul_one]

end Grid

end ExperimentLib.Leung
