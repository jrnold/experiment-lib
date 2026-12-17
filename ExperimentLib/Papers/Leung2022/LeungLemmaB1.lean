/-
M13g: Lemma B.1 of Leung (2022) in full: the cross-cluster covariance term `[B]` of eq. (AB) is
`≲ (n mₙ)^{-1/2}`.

Leung splits `Var(θ̂) = [A] + [B]` (eq. (AB)), where `[A]` sums `Cov(Zᵢ, Zⱼ)` over `j ∈ Λᵢ`
(units whose exposure neighborhoods share a cluster with `i`'s) and `[B]` over `j ∉ Λᵢ`
(`var_expHat_eq_termA_add_termB`). For `j ∉ Λᵢ` the paper conditions on the clusters each unit
watches, `Fᵢ(κₙ)`, which are disjoint; the summand `Zᵢ` then moves by at most `ψ(max(tᵢ, κₙ))`,
where `tᵢ` is the distance from `i` to the boundary of its own cluster (eq. (e1290urt2g0)).

* `abs_Cov_expZ_le_disjoint` (step 1, near pairs): `|Cov(Zᵢ, Zⱼ)| ≤ K (ψ(max(κ, τᵢ)) +
  ψ(max(κ, τⱼ)))` with `K = 2W₄²(2Y + Ψ₀)`, for any radius `τᵢ` within which every unit lies in
  `i`'s cluster. **This keeps the correction to the paper's slip**
  (`docs/notes/leung-proof-check.md`, finding 3): the paper writes `c ψ(max{t, κₙ})` with `t = tᵢ`
  only, but `Cov(X_i, R_j)` is controlled by `tⱼ`; both terms appear.
* `abs_Cov_expZ_le_far` (step 1, far pairs): `|Cov(Zᵢ, Zⱼ)| ≤ K ψ((ρᵢⱼ − D)/2)` once
  `ρᵢⱼ ≥ 2κ + D`, with `D` the cluster diameter (the paper's `ψ(s/2 − rₙ)`).
* `abs_termB_le_count` (step 2, abstract): with at most `N` units within `2κ + D` of any unit,
  `|[B]| ≤ (1/n²) (2KN ∑ᵢ ψ(max(κ, τᵢ)) + n K T)`.
* On the grid (`Leung` namespace): `τᵢ = (r − ρ(cᵢ, i))/2` with `cᵢ` the centre of `i`'s cell
  works (`cell_eq_of_dist_le_depth`), and the contour count `|J(t, C_k)| ≲ r` gives
  `∑ᵢ ψ(τᵢ) ≤ |cells| · c(r + 1)(2Ψ₀ + Sψ)` (`sum_psi_depth_le`).
* `abs_termB_le_grid`: the explicit finite-sample bound, and `abs_termB_le_sqrt`: with `r ≥ 1`,
  `r² ≤ c₀ n/m`, at most `m ≤ n` occupied cells, `|[B]| ≤ C/√(n m)` with `C` explicit.
-/
module

public import ExperimentLib.Papers.Leung2022.LeungGrid
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U C X : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]
  [PseudoMetricSpace X]

/-! ### The decomposition `Var(θ̂) = [A] + [B]` -/

/-- Leung's [term `[A]` of eq. (AB)](goal): `(1/n²) ∑ᵢ ∑_{j ∈ Λᵢ} Cov(Zᵢ, Zⱼ)`, where `j ∈ Λᵢ`
iff [the clusters watched by `i` and `j`](hyp:Γ) overlap. -/
noncomputable def termA (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (clus : U → C) (Γ : U → Finset C)
    (μ : U → (U → Bool) → ℝ) : ℝ :=
  (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ i, ∑ j ∈ univ.filter (fun j => ¬ Disjoint (Γ i) (Γ j)),
    (design (C := C) p hp0.le hp1.le).Cov (expZ p clus Γ μ i) (expZ p clus Γ μ j)

/-- Leung's [term `[B]` of eq. (AB)](goal): `(1/n²) ∑ᵢ ∑_{j ∉ Λᵢ} Cov(Zᵢ, Zⱼ)`, the pairs
whose [watched clusters](hyp:Γ) are disjoint. -/
noncomputable def termB (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (clus : U → C) (Γ : U → Finset C)
    (μ : U → (U → Bool) → ℝ) : ℝ :=
  (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ i, ∑ j ∈ univ.filter (fun j => Disjoint (Γ i) (Γ j)),
    (design (C := C) p hp0.le hp1.le).Cov (expZ p clus Γ μ i) (expZ p clus Γ μ j)

omit [DecidableEq U] in
/-- **Eq. (AB).** `Var(θ̂) = [A] + [B]`. -/
theorem var_expHat_eq_termA_add_termB (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (clus : U → C)
    (Γ : U → Finset C) (μ : U → (U → Bool) → ℝ) :
    (design (C := C) p hp0.le hp1.le).Var (expHat p clus Γ μ)
      = termA p hp0 hp1 clus Γ μ + termB p hp0 hp1 clus Γ μ := by
  have hsum : expHat p clus Γ μ
      = fun z => ∑ i, (1 / (Fintype.card U : ℝ)) * expZ p clus Γ μ i z := by
    funext z; unfold expHat expZ; rw [Finset.mul_sum]
  rw [hsum, FiniteDesign.Var_linear_comb]
  unfold termA termB
  rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_comm, Finset.sum_filter_add_sum_filter_not, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-! ### Step 1: covariance bounds for `j ∉ Λᵢ` -/

omit [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- The weight bound of step 1: with watched-cluster counts at most four,
`2(WᵢY·Wⱼeⱼ + Wᵢeᵢ·WⱼY + Wᵢeᵢ·Wⱼeⱼ) ≤ K (eᵢ + eⱼ)` for `0 ≤ eᵢ, eⱼ ≤ Ψ₀`,
`K = 2W₄²(2Y + Ψ₀)`. -/
lemma weight_cov_le (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (Γ : U → Finset C)
    (hΓ4 : ∀ i, (Γ i).card ≤ 4) (Ymax Ψ₀ : ℝ) (hY0 : 0 ≤ Ymax) (i j : U) (ei ej : ℝ) (hei : 0 ≤ ei)
    (hej : 0 ≤ ej) (hei' : ei ≤ Ψ₀)
    (hej' : ej ≤ Ψ₀) :
    2 * ((1 / p ^ (Γ i).card + 1 / (1 - p) ^ (Γ i).card) * Ymax *
          ((1 / p ^ (Γ j).card + 1 / (1 - p) ^ (Γ j).card) * ej) +
        (1 / p ^ (Γ i).card + 1 / (1 - p) ^ (Γ i).card) * ei *
          ((1 / p ^ (Γ j).card + 1 / (1 - p) ^ (Γ j).card) * Ymax) +
        (1 / p ^ (Γ i).card + 1 / (1 - p) ^ (Γ i).card) * ei *
          ((1 / p ^ (Γ j).card + 1 / (1 - p) ^ (Γ j).card) * ej))
      ≤ 2 * (1 / p ^ 4 + 1 / (1 - p) ^ 4) ^ 2 * (2 * Ymax + Ψ₀) * (ei + ej) := by
  set W := 1 / p ^ 4 + 1 / (1 - p) ^ 4
  have hwpos : ∀ k : ℕ, 0 ≤ 1 / p ^ k + 1 / (1 - p) ^ k := fun k => by
    have : (0 : ℝ) < p ^ k := pow_pos hp0 _
    have : (0 : ℝ) < (1 - p) ^ k := pow_pos (by linarith) _
    positivity
  have hwi := weight_le_four p hp0 hp1 _ (hΓ4 i)
  have hwj := weight_le_four p hp0 hp1 _ (hΓ4 j)
  have hwi0 := hwpos (Γ i).card; have hwj0 := hwpos (Γ j).card
  have hW0 : 0 ≤ W := hwpos 4
  have hΨ : 0 ≤ Ψ₀ := hei.trans hei'
  calc _ ≤ 2 * (W * Ymax * (W * ej) + W * ei * (W * Ymax) + W * ei * (W * Ψ₀)) := by gcongr
    _ = 2 * W ^ 2 * (Ymax * ej + (Ymax + Ψ₀) * ei) := by ring
    _ ≤ 2 * W ^ 2 * (2 * Ymax + Ψ₀) * (ei + ej) := by
        rw [mul_assoc (2 * W ^ 2)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith

section Step1

variable (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (clus : U → C) (pos : U → X) (Γ : U → Finset C)
  (hΓ4 : ∀ i, (Γ i).card ≤ 4) (μ : U → (U → Bool) → ℝ) (Ymax : ℝ) (hY0 : 0 ≤ Ymax)
  (hY : ∀ k d, |μ k d| ≤ Ymax) (ψ : ℝ → ℝ) (Ψ₀ : ℝ) (hψ0 : ∀ s, 0 ≤ ψ s)
  (hψmax : ∀ s, ψ s ≤ Ψ₀)
  (hψ : ∀ i (s : ℝ) (d d' : U → Bool), (∀ j ∈ ballU pos i s, d j = d' j) →
      |μ i d - μ i d'| ≤ ψ s)

omit [DecidableEq U] in
include hΓ4 hY0 hY hψ0 hψmax hψ in
/-- **Lemma B.1, step 1, for `j ∉ Λᵢ` (corrected).** Suppose [every unit within `κ ≥ 0` of `i`
lies in a cluster `i` watches](hyp:hcov,hκ) and [every unit within `τᵢ` of `i` lies in `i`'s own
cluster](hyp:hτ). If [the watched sets of `i` and `j` are disjoint](hyp:hij) (`j ∉ Λᵢ`), then
`|Cov(Zᵢ, Zⱼ)| ≤ K (ψ(max(κ, τᵢ)) + ψ(max(κ, τⱼ)))` with `K = 2W₄²(2Y + Ψ₀)`. The paper's
version has only the `τᵢ` term (finding 3 of the proof check); both are needed. -/
theorem abs_Cov_expZ_le_disjoint (κ : ℝ) (hκ : 0 ≤ κ)
    (hcov : ∀ i, ∀ k ∈ ballU pos i κ, clus k ∈ Γ i) (τ : U → ℝ)
    (hτ : ∀ i k, dist (pos i) (pos k) ≤ τ i → clus k = clus i) (i j : U)
    (hij : Disjoint (Γ i) (Γ j)) :
    |(design (C := C) p hp0.le hp1.le).Cov (expZ p clus Γ μ i) (expZ p clus Γ μ j)|
      ≤ 2 * (1 / p ^ 4 + 1 / (1 - p) ^ 4) ^ 2 * (2 * Ymax + Ψ₀)
          * (ψ (max κ (τ i)) + ψ (max κ (τ j))) := by
  have hS : ∀ i, ∀ k ∈ ballU pos i (max κ (τ i)), clus k ∈ Γ i := by
    intro i k hk
    have hd := (Finset.mem_filter.mp hk).2
    rcases le_max_iff.mp hd with h | h
    · exact hcov i k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · rw [hτ i k h]
      exact hcov i i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hκ]⟩)
  have h := abs_Cov_expZ_le p hp0 hp1 clus Γ μ i j (Γ i) (Γ j) hij le_rfl le_rfl
    (ballU pos i (max κ (τ i))) (ballU pos j (max κ (τ j))) (hS i) (hS j)
    (ψ (max κ (τ i))) (ψ (max κ (τ j))) (hψ i _) (hψ j _) Ymax hY
  dsimp only at h
  exact h.trans (weight_cov_le p hp0 hp1 Γ hΓ4 Ymax Ψ₀ hY0 i j _ _ (hψ0 _) (hψ0 _)
    (hψmax _) (hψmax _))

omit [DecidableEq U] in
include hΓ4 hY0 hY hψ0 hψmax hψ in
/-- **Lemma B.1, step 1, far pairs** (the paper's case `s > 4rₙ`). If [`i`'s watched clusters
are those of units within `κ`](hyp:hΓ), [clusters have diameter `< D`](hyp:hD) and
[`ρᵢⱼ ≥ 2κ + D`](hyp:hfar), then `|Cov(Zᵢ, Zⱼ)| ≤ K ψ((ρᵢⱼ − D)/2)`. -/
theorem abs_Cov_expZ_le_far (κ D : ℝ) (hΓ : ∀ i, Γ i ⊆ ballC clus pos i κ)
    (hD : ∀ j k, clus j = clus k → dist (pos j) (pos k) < D) (i j : U)
    (hfar : 2 * κ + D ≤ dist (pos i) (pos j)) :
    |(design (C := C) p hp0.le hp1.le).Cov (expZ p clus Γ μ i) (expZ p clus Γ μ j)|
      ≤ 2 * (1 / p ^ 4 + 1 / (1 - p) ^ 4) ^ 2 * (2 * Ymax + Ψ₀)
          * ψ ((dist (pos i) (pos j) - D) / 2) := by
  set a := (dist (pos i) (pos j) - D) / 2 with ha
  have hκa : κ ≤ a := by rw [ha]; linarith
  have h := abs_Cov_expZ_le p hp0 hp1 clus Γ μ i j (ballC clus pos i a) (ballC clus pos j a)
    (disjoint_ballC clus pos D hD i j a (by rw [ha]; linarith))
    ((hΓ i).trans (ballC_mono clus pos i hκa)) ((hΓ j).trans (ballC_mono clus pos j hκa))
    (ballU pos i a) (ballU pos j a)
    (fun k hk => Finset.mem_image_of_mem clus hk) (fun k hk => Finset.mem_image_of_mem clus hk)
    (ψ a) (ψ a) (hψ i a) (hψ j a) Ymax hY
  dsimp only at h
  refine h.trans ?_
  set W := 1 / p ^ 4 + 1 / (1 - p) ^ 4
  have hwpos : ∀ k : ℕ, 0 ≤ 1 / p ^ k + 1 / (1 - p) ^ k := fun k => by
    have : (0 : ℝ) < p ^ k := pow_pos hp0 _
    have : (0 : ℝ) < (1 - p) ^ k := pow_pos (by linarith) _
    positivity
  have hwi := weight_le_four p hp0 hp1 _ (hΓ4 i)
  have hwj := weight_le_four p hp0 hp1 _ (hΓ4 j)
  have hwi0 := hwpos (Γ i).card; have hwj0 := hwpos (Γ j).card
  have hψa := hψ0 a; have hψm := hψmax a
  calc _ ≤ 2 * (W * Ymax * (W * ψ a) + W * ψ a * (W * Ymax) + W * ψ a * (W * Ψ₀)) := by
          gcongr
    _ = 2 * W ^ 2 * (2 * Ymax + Ψ₀) * ψ a := by ring

/-! ### Step 2: summing the covariance bounds -/

omit [DecidableEq U] in
include hΓ4 hY0 hY hψ0 hψmax hψ in
/-- **Lemma B.1, pairwise form.** Under the hypotheses of `abs_Cov_expZ_le_disjoint` and
`abs_Cov_expZ_le_far`, `|[B]| ≤ (1/n²) ∑ᵢ ∑ⱼ bᵢⱼ` with `bᵢⱼ = K (ψ(max(κ, τᵢ)) + ψ(max(κ, τⱼ)))`
for `ρᵢⱼ < 2κ + D` and `bᵢⱼ = K ψ((ρᵢⱼ − D)/2)` otherwise. -/
theorem abs_termB_le (κ D : ℝ) (hκ : 0 ≤ κ) (hΓ : ∀ i, Γ i ⊆ ballC clus pos i κ)
    (hcov : ∀ i, ∀ k ∈ ballU pos i κ, clus k ∈ Γ i)
    (hD : ∀ j k, clus j = clus k → dist (pos j) (pos k) < D) (τ : U → ℝ)
    (hτ : ∀ i k, dist (pos i) (pos k) ≤ τ i → clus k = clus i) :
    let K := 2 * (1 / p ^ 4 + 1 / (1 - p) ^ 4) ^ 2 * (2 * Ymax + Ψ₀)
    |termB p hp0 hp1 clus Γ μ| ≤ (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ i, ∑ j,
      (if dist (pos i) (pos j) < 2 * κ + D then K * (ψ (max κ (τ i)) + ψ (max κ (τ j)))
       else K * ψ ((dist (pos i) (pos j) - D) / 2)) := by
  intro K
  have hW0 : 0 ≤ 1 / p ^ 4 + 1 / (1 - p) ^ 4 := by
    have : (0 : ℝ) < p ^ 4 := pow_pos hp0 _
    have : (0 : ℝ) < (1 - p) ^ 4 := pow_pos (by linarith) _
    positivity
  have hΨ : 0 ≤ Ψ₀ := (hψ0 0).trans (hψmax 0)
  have hK : 0 ≤ K := by positivity
  unfold termB
  rw [abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun j hj => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => ?_)
  · have hij := (Finset.mem_filter.mp hj).2
    split_ifs with hnear
    · exact abs_Cov_expZ_le_disjoint p hp0 hp1 clus pos Γ hΓ4 μ Ymax hY0 hY ψ Ψ₀ hψ0 hψmax hψ
        κ hκ hcov τ hτ i j hij
    · push Not at hnear
      exact abs_Cov_expZ_le_far p hp0 hp1 clus pos Γ hΓ4 μ Ymax hY0 hY ψ Ψ₀ hψ0 hψmax hψ κ D hΓ
        hD i j hnear
  · split_ifs
    · exact mul_nonneg hK (add_nonneg (hψ0 _) (hψ0 _))
    · exact mul_nonneg hK (hψ0 _)

omit [DecidableEq U] in
include hΓ4 hY0 hY hψ0 hψmax hψ in
/-- **Lemma B.1, step 2 (abstract counting).** If [every unit has at most `N` units within
`2κ + D`](hyp:hN) and [its far sum `∑_{ρᵢⱼ ≥ 2κ+D} ψ((ρᵢⱼ − D)/2)` is at most `T`](hyp:hT), then
`|[B]| ≤ (1/n²) (2KN ∑ᵢ ψ(max(κ, τᵢ)) + n K T)`. The near pairs contribute through the depth
`τᵢ` of each unit inside its cluster (Leung's contour sets `J(t, C_k)`), the far pairs through
the decay of `ψ`. -/
theorem abs_termB_le_count (κ D : ℝ) (hκ : 0 ≤ κ) (hΓ : ∀ i, Γ i ⊆ ballC clus pos i κ)
    (hcov : ∀ i, ∀ k ∈ ballU pos i κ, clus k ∈ Γ i)
    (hD : ∀ j k, clus j = clus k → dist (pos j) (pos k) < D) (τ : U → ℝ)
    (hτ : ∀ i k, dist (pos i) (pos k) ≤ τ i → clus k = clus i) (N T : ℝ)
    (hN : ∀ i, ((Finset.univ.filter fun j => dist (pos i) (pos j) < 2 * κ + D).card : ℝ) ≤ N)
    (hT : ∀ i, ∑ j ∈ Finset.univ.filter (fun j => ¬ dist (pos i) (pos j) < 2 * κ + D),
      ψ ((dist (pos i) (pos j) - D) / 2) ≤ T) :
    let K := 2 * (1 / p ^ 4 + 1 / (1 - p) ^ 4) ^ 2 * (2 * Ymax + Ψ₀)
    |termB p hp0 hp1 clus Γ μ| ≤ (1 / (Fintype.card U : ℝ)) ^ 2 *
      (2 * K * N * ∑ i, ψ (max κ (τ i)) + (Fintype.card U : ℝ) * K * T) := by
  intro K
  have hW0 : 0 ≤ 1 / p ^ 4 + 1 / (1 - p) ^ 4 := by
    have : (0 : ℝ) < p ^ 4 := pow_pos hp0 _
    have : (0 : ℝ) < (1 - p) ^ 4 := pow_pos (by linarith) _
    positivity
  have hΨ : 0 ≤ Ψ₀ := (hψ0 0).trans (hψmax 0)
  have hK : 0 ≤ K := by positivity
  refine (abs_termB_le p hp0 hp1 clus pos Γ hΓ4 μ Ymax hY0 hY ψ Ψ₀ hψ0 hψmax hψ κ D hκ hΓ hcov
    hD τ hτ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  set g : U → ℝ := fun i => ψ (max κ (τ i))
  set near : U → U → Prop := fun i j => dist (pos i) (pos j) < 2 * κ + D
  have hg0 : ∀ i, 0 ≤ g i := fun i => hψ0 _
  -- split each row into near and far parts
  have hrow : ∀ i, (∑ j, (if near i j then K * (g i + g j)
        else K * ψ ((dist (pos i) (pos j) - D) / 2)))
      = K * ∑ j ∈ univ.filter (near i), (g i + g j)
        + K * ∑ j ∈ univ.filter (fun j => ¬ near i j), ψ ((dist (pos i) (pos j) - D) / 2) := by
    intro i
    rw [Finset.sum_ite, Finset.mul_sum, Finset.mul_sum]
  simp only [g, near] at hrow
  rw [Finset.sum_congr rfl fun i _ => hrow i, Finset.sum_add_distrib]
  -- the near part is symmetric
  have hswap : ∑ i, ∑ j ∈ univ.filter (near i), g j
      = ∑ i, ((univ.filter (near i)).card : ℝ) * g i := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hf : univ.filter (fun i => near i j) = univ.filter (near j) := by
      ext i; simp only [near, Finset.mem_filter, Finset.mem_univ, true_and, dist_comm]
    rw [hf]
  have hnearsum : ∑ i, K * ∑ j ∈ univ.filter (near i), (g i + g j)
      ≤ 2 * K * N * ∑ i, g i := by
    rw [← Finset.mul_sum]
    have e : ∑ i, ∑ j ∈ univ.filter (near i), (g i + g j)
        = 2 * ∑ i, ((univ.filter (near i)).card : ℝ) * g i := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hswap]
      ring
    rw [e, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_right (hN i) (hg0 i)
    nlinarith
  have hfarsum : ∑ i, K * ∑ j ∈ univ.filter (fun j => ¬ near i j),
      ψ ((dist (pos i) (pos j) - D) / 2) ≤ (Fintype.card U : ℝ) * K * T := by
    calc _ ≤ ∑ _i : U, K * T := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hT i) hK
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  exact add_le_add hnearsum hfarsum

end Step1

end ExperimentLib

/-! ### The grid -/

namespace ExperimentLib.Leung

/-- The [centre](goal) of [the grid cell `k`](hyp:k) of side `2r`. -/
noncomputable def cellCenter (r : ℝ) (k : ℤ × ℤ) : ℝ × ℝ :=
  (((k.1 : ℝ) + 1 / 2) * (2 * r), ((k.2 : ℝ) + 1 / 2) * (2 * r))

lemma abs_sub_floor_center_le {r : ℝ} (hr : 0 < r) (a : ℝ) :
    |a - ((⌊a / (2 * r)⌋ : ℝ) + 1 / 2) * (2 * r)| ≤ r := by
  have hw : (0 : ℝ) < 2 * r := by positivity
  have h1 := Int.floor_le (a / (2 * r))
  have h2 := Int.lt_floor_add_one (a / (2 * r))
  have e1 : (⌊a / (2 * r)⌋ : ℝ) * (2 * r) ≤ a := by rwa [le_div_iff₀ hw] at h1
  have e2 : a < ((⌊a / (2 * r)⌋ : ℝ) + 1) * (2 * r) := by rwa [div_lt_iff₀ hw] at h2
  rw [abs_le]; constructor <;> nlinarith

lemma floor_eq_of_abs_sub_center_lt {r : ℝ} (hr : 0 < r) (k : ℤ) (y : ℝ)
    (h : |y - ((k : ℝ) + 1 / 2) * (2 * r)| < r) : ⌊y / (2 * r)⌋ = k := by
  have hw : (0 : ℝ) < 2 * r := by positivity
  have h' := abs_lt.mp h
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ hw]; nlinarith
  · rw [div_lt_iff₀ hw]; nlinarith

/-- Every point is within `r` of the centre of its cell. -/
theorem dist_cellCenter_le {r : ℝ} (hr : 0 < r) (x : ℝ × ℝ) :
    dist (cellCenter r (cell r x)) x ≤ r := by
  simp only [cellCenter, cell]
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_sub_comm, abs_sub_comm (_ * _)]
  exact ⟨abs_sub_floor_center_le hr _, abs_sub_floor_center_le hr _⟩

/-- A point closer to `x` than `x`'s distance `r − ρ(c, x)` to the boundary of its cell lies in
the same cell. -/
theorem cell_eq_of_dist_lt {r : ℝ} (hr : 0 < r) (x y : ℝ × ℝ)
    (h : dist x y < r - dist (cellCenter r (cell r x)) x) : cell r y = cell r x := by
  have hc : dist (cellCenter r (cell r x)) y < r :=
    lt_of_le_of_lt (dist_triangle _ x _) (by linarith)
  simp only [cellCenter] at hc
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hc
  simp only [cell, Prod.mk.injEq]
  constructor
  · exact floor_eq_of_abs_sub_center_lt hr _ _ (by rw [abs_sub_comm]; exact hc.1)
  · exact floor_eq_of_abs_sub_center_lt hr _ _ (by rw [abs_sub_comm]; exact hc.2)

/-- The [depth](goal) `τ = (r − ρ(c, x))/2` of [a point](hyp:x) inside its cell: half its
distance to the cell's boundary. -/
noncomputable def depth (r : ℝ) (x : ℝ × ℝ) : ℝ := (r - dist (cellCenter r (cell r x)) x) / 2

/-- Every point within the depth of `x` lies in `x`'s cell. -/
theorem cell_eq_of_dist_le_depth {r : ℝ} (hr : 0 < r) (x y : ℝ × ℝ)
    (h : dist x y ≤ depth r x) : cell r y = cell r x := by
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist x y) with h0 | h0
  · rw [dist_eq_zero.mp h0.symm]
  · apply cell_eq_of_dist_lt hr
    unfold depth at h
    linarith

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- `ψ((w − 1)₊/2) ≤ 1[w ≤ 1] Ψ₀ + (w + 1) ψ(w/6)`. -/
lemma psi_shift_le (ψ : ℝ → ℝ) (hψ0 : ∀ s, 0 ≤ ψ s) (hanti : Antitone ψ) (Ψ₀ : ℝ)
    (hψmax : ∀ s, ψ s ≤ Ψ₀) (w : ℕ) :
    ψ (((w - 1 : ℕ) : ℝ) / 2) ≤ (if w ≤ 1 then Ψ₀ else 0) + ((w : ℝ) + 1) * ψ (w / 6) := by
  have h6 := hψ0 ((w : ℝ) / 6)
  split_ifs with hw
  · have : 0 ≤ ((w : ℝ) + 1) * ψ (w / 6) := by positivity
    linarith [hψmax (((w - 1 : ℕ) : ℝ) / 2)]
  · push Not at hw
    have hc : (((w - 1 : ℕ) : ℝ)) = (w : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have hw' : (2 : ℝ) ≤ w := by exact_mod_cast hw
    have hle : ψ (((w - 1 : ℕ) : ℝ) / 2) ≤ ψ (w / 6) := hanti (by rw [hc]; linarith)
    nlinarith

omit [DecidableEq U] in
/-- **The contour count of Lemma B.1.** On `ρ₀`-separated units and the grid of side `2r`,
`∑ᵢ ψ(τᵢ) ≤ |cells| · c (r + 1)(2Ψ₀ + Sψ)` for the depth `τᵢ` of unit `i` in its cell, with
`c = 4(1/ρ₀ + 1)(2/ρ₀ + 1)`. A cell holds at most `c(u + 1)` units at distance `[u, u + 1)` from
its centre (Leung's `|J(t, C_k)| ≤ c'(rₙ − t)`), and `∑ₛ ψ(s/2)` is finite. -/
theorem sum_psi_depth_le {ρ₀ : ℝ} (hρ : 0 < ρ₀) (r : ℝ) (hr : 0 < r) (pos : U → ℝ × ℝ)
    (hsep : ∀ i j, i ≠ j → ρ₀ ≤ dist (pos i) (pos j)) (ψ : ℝ → ℝ) (hψ0 : ∀ s, 0 ≤ ψ s)
    (hanti : Antitone ψ) (Ψ₀ : ℝ) (hψmax : ∀ s, ψ s ≤ Ψ₀) (Sψ : ℝ)
    (hS : ∀ N : ℕ, ∑ s ∈ Finset.range N, ((s : ℝ) + 1) * ψ (s / 6) ≤ Sψ) :
    ∑ i, ψ (depth r (pos i))
      ≤ ((cells r pos).card : ℝ) * (4 * (1 / ρ₀ + 1) * (2 / ρ₀ + 1) * (r + 1) * (2 * Ψ₀ + Sψ)) := by
  classical
  set c := 4 * (1 / ρ₀ + 1) * (2 / ρ₀ + 1)
  have hc : 0 ≤ c := by positivity
  have hΨ : 0 ≤ Ψ₀ := (hψ0 0).trans (hψmax 0)
  set R := ⌊r⌋₊
  have hR : (R : ℝ) ≤ r := Nat.floor_le hr.le
  set ρc : U → ℝ := fun i => dist (cellCenter r (cell r (pos i))) (pos i)
  set u : U → ℕ := fun i => ⌊ρc i⌋₊
  have hρc0 : ∀ i, 0 ≤ ρc i := fun i => dist_nonneg
  have hρcr : ∀ i, ρc i ≤ r := fun i => dist_cellCenter_le hr (pos i)
  have hu : ∀ i, u i ≤ R := fun i => Nat.floor_le_floor (hρcr i)
  set g : ℕ → ℝ := fun v => ψ (((R - v - 1 : ℕ) : ℝ) / 2)
  -- step a: each depth term is bounded by its contour level
  have ha : ∀ i, ψ (depth r (pos i)) ≤ g (u i) := by
    intro i
    apply hanti
    have h1 : (u i : ℝ) ≤ ρc i := Nat.floor_le (hρc0 i)
    have h2 : ρc i < u i + 1 := Nat.lt_floor_add_one _
    have h3 : (((R - u i - 1 : ℕ) : ℝ)) ≤ r - ρc i := by
      by_cases hh : u i + 1 ≤ R
      · have e : (((R - u i - 1 : ℕ) : ℝ)) = (R : ℝ) - u i - 1 := by
          rw [Nat.sub_sub, Nat.cast_sub hh]; push_cast; ring
        rw [e]; linarith
      · have e : R - u i - 1 = 0 := by omega
        rw [e]; simp only [Nat.cast_zero]; linarith [hρcr i]
    unfold depth
    simp only [ρc] at h3
    linarith
  -- step b: the sum over one cell
  have hcell : ∀ k ∈ cells r pos,
      ∑ i ∈ univ.filter (fun i => cell r (pos i) = k), g (u i) ≤ c * (r + 1) * (2 * Ψ₀ + Sψ) := by
    intro k _
    set F := univ.filter (fun i => cell r (pos i) = k)
    rw [← Finset.sum_fiberwise_of_maps_to (s := F) (t := Finset.range (R + 1)) (g := u)
      (fun i _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hu i)))]
    have hcount : ∀ v : ℕ, ((F.filter fun i => u i = v).card : ℝ) ≤ c * ((v : ℝ) + 1) := by
      intro v
      rw [← card_image_pos pos (injective_of_sep hρ pos hsep) (F.filter fun i => u i = v)]
      refine ExperimentLib.Deps.card_annulus_le (x := cellCenter r k) hρ (Nat.cast_nonneg v)
        (sep_image pos hsep _) ?_
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      have hiF := (Finset.mem_filter.mp hi)
      have hk : cell r (pos i) = k := (Finset.mem_filter.mp hiF.1).2
      have hv : u i = v := hiF.2
      have e : dist (cellCenter r k) (pos i) = ρc i := by simp only [ρc, hk]
      rw [e, ← hv]
      exact ⟨Nat.floor_le (hρc0 i), Nat.lt_floor_add_one _⟩
    calc ∑ v ∈ Finset.range (R + 1), ∑ i ∈ F.filter (fun i => u i = v), g (u i)
        = ∑ v ∈ Finset.range (R + 1), ((F.filter fun i => u i = v).card : ℝ) * g v := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2],
            Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ Finset.range (R + 1), c * (r + 1) * g v := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hvR : (v : ℝ) ≤ R := by
            exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
          refine mul_le_mul_of_nonneg_right ((hcount v).trans ?_) (hψ0 _)
          exact mul_le_mul_of_nonneg_left (by linarith) hc
      _ = c * (r + 1) * ∑ v ∈ Finset.range (R + 1), ψ (((v - 1 : ℕ) : ℝ) / 2) := by
          rw [← Finset.mul_sum]
          congr 1
          rw [← Finset.sum_range_reflect (fun v => ψ (((v - 1 : ℕ) : ℝ) / 2)) (R + 1)]
          refine Finset.sum_congr rfl fun v hv => ?_
          have hv' := Finset.mem_range.mp hv
          simp only [g]
          congr 3
      _ ≤ c * (r + 1) * (2 * Ψ₀ + Sψ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (Finset.sum_le_sum fun w _ => psi_shift_le ψ hψ0 hanti Ψ₀ hψmax w).trans ?_
          rw [Finset.sum_add_distrib]
          refine add_le_add ?_ (hS (R + 1))
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hcard : ((Finset.range (R + 1)).filter (fun w => w ≤ 1)).card ≤ 2 := by
            refine (Finset.card_le_card (t := Finset.range 2) fun w hw => ?_).trans (by simp)
            have := (Finset.mem_filter.mp hw).2
            exact Finset.mem_range.mpr (by omega)
          have : (((Finset.range (R + 1)).filter (fun w => w ≤ 1)).card : ℝ) ≤ 2 := by
            exact_mod_cast hcard
          nlinarith
  calc ∑ i, ψ (depth r (pos i)) ≤ ∑ i, g (u i) := Finset.sum_le_sum fun i _ => ha i
    _ = ∑ k ∈ cells r pos, ∑ i ∈ univ.filter (fun i => cell r (pos i) = k), g (u i) := by
        exact (Finset.sum_fiberwise_of_maps_to (s := univ) (t := cells r pos)
          (g := fun i => cell r (pos i)) (f := fun i => g (u i))
          (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i))).symm
    _ ≤ ∑ _k ∈ cells r pos, c * (r + 1) * (2 * Ψ₀ + Sψ) := Finset.sum_le_sum hcell
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

omit [DecidableEq U] in
/-- **Lemma B.1 on the grid, explicit.** Let [units be `ρ₀`-separated in the plane](hyp:hsep),
clusters the grid cells of side `2r`, exposure radius `r/2`, [outcomes bounded](hyp:hY) and
[Assumption 3 hold with `ψ` nonnegative, nonincreasing, `ψ ≤ Ψ₀` and
`∑ₛ (s+1) ψ(s/6) ≤ Sψ`](hyp:hψ,hψ0,hanti,hψmax,hS). Then for [`p ∈ (0,1)`](hyp:hp0,hp1)
`|[B]| ≤ (1/n²) (2K (6r/ρ₀ + 1)² |cells| c (r + 1)(2Ψ₀ + Sψ) + n K c Sψ)`, with
`K = 2W₄²(2Y + Ψ₀)` and `c = 4(1/ρ₀ + 1)(2/ρ₀ + 1)`. -/
theorem abs_termB_le_grid {ρ₀ : ℝ} (hρ : 0 < ρ₀) (r : ℝ) (hr : 0 < r) (pos : U → ℝ × ℝ)
    (hsep : ∀ i j, i ≠ j → ρ₀ ≤ dist (pos i) (pos j))
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (μ : U → (U → Bool) → ℝ) (Ymax : ℝ) (hY0 : 0 ≤ Ymax) (hY : ∀ k d, |μ k d| ≤ Ymax)
    (ψ : ℝ → ℝ) (Ψ₀ : ℝ) (hψ0 : ∀ s, 0 ≤ ψ s) (hψmax : ∀ s, ψ s ≤ Ψ₀) (hanti : Antitone ψ)
    (hψ : ∀ i (s : ℝ) (d d' : U → Bool), (∀ j ∈ ballU pos i s, d j = d' j) →
      |μ i d - μ i d'| ≤ ψ s)
    (Sψ : ℝ) (hS : ∀ N : ℕ, ∑ s ∈ Finset.range N, ((s : ℝ) + 1) * ψ (s / 6) ≤ Sψ) :
    let K := 2 * (1 / p ^ 4 + 1 / (1 - p) ^ 4) ^ 2 * (2 * Ymax + Ψ₀)
    let c := 4 * (1 / ρ₀ + 1) * (2 / ρ₀ + 1)
    |termB p hp0 hp1 (gridClus r pos) (gridΓ r pos) μ|
      ≤ (1 / (Fintype.card U : ℝ)) ^ 2 * (2 * K * (2 * (3 * r) / ρ₀ + 1) ^ 2 *
          (((cells r pos).card : ℝ) * (c * (r + 1) * (2 * Ψ₀ + Sψ)))
        + (Fintype.card U : ℝ) * K * (c * Sψ)) := by
  intro K c
  have hW0 : 0 ≤ 1 / p ^ 4 + 1 / (1 - p) ^ 4 := by
    have : (0 : ℝ) < p ^ 4 := pow_pos hp0 _
    have : (0 : ℝ) < (1 - p) ^ 4 := pow_pos (by linarith) _
    positivity
  have hΨ : 0 ≤ Ψ₀ := (hψ0 0).trans (hψmax 0)
  have hK : 0 ≤ K := by positivity
  have h := abs_termB_le_count p hp0 hp1 (gridClus r pos) pos (gridΓ r pos)
    (card_gridΓ_le r hr pos) μ Ymax hY0 hY ψ Ψ₀ hψ0 hψmax hψ (r / 2) (2 * r) (by positivity)
    (fun i => le_rfl) (fun i k hk => Finset.mem_image_of_mem _ hk) (gridClus_diam r hr pos)
    (fun i => depth r (pos i)) (fun i k h => Subtype.ext (cell_eq_of_dist_le_depth hr _ _ h))
    _ _ (card_near_le hρ r hr pos hsep) (far_sum_le hρ r pos hsep ψ hψ0 hanti Sψ hS)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hsum : ∑ i, ψ (max (r / 2) (depth r (pos i)))
      ≤ ((cells r pos).card : ℝ) * (c * (r + 1) * (2 * Ψ₀ + Sψ)) :=
    (Finset.sum_le_sum fun i _ => hanti (le_max_right _ _)).trans
      (sum_psi_depth_le hρ r hr pos hsep ψ hψ0 hanti Ψ₀ hψmax Sψ hS)
  have hN0 : 0 ≤ 2 * K * (2 * (3 * r) / ρ₀ + 1) ^ 2 := by positivity
  exact add_le_add (mul_le_mul_of_nonneg_left hsum hN0) le_rfl

/-- The arithmetic behind the rate: with [`r ≥ 1`](hyp:hr1), [`r² ≤ c₀ n/m`](hyp:hr2),
[`0 < m ≤ n`](hyp:hm,hmn) and [at most `m` cells](hyp:hC),
`(1/n²)(A (6r/ρ₀ + 1)² |cells| (r + 1) + n B) ≤ (2A(6/ρ₀ + 1)² c₀^{3/2} + B)/√(n m)`. -/
lemma rateB_le {ρ₀ r n m c₀ A B cardC : ℝ} (hρ : 0 < ρ₀) (hm : 0 < m) (hmn : m ≤ n)
    (hr1 : 1 ≤ r) (hr2 : r ^ 2 ≤ c₀ * n / m) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC0 : 0 ≤ cardC)
    (hC : cardC ≤ m) :
    (1 / n) ^ 2 * (A * (2 * (3 * r) / ρ₀ + 1) ^ 2 * (cardC * (r + 1)) + n * B)
      ≤ (2 * A * (6 / ρ₀ + 1) ^ 2 * c₀ * Real.sqrt c₀ + B) / Real.sqrt (n * m) := by
  have hn : 0 < n := lt_of_lt_of_le hm hmn
  have hr0 : 0 < r := by linarith
  have hmr : m * r ^ 2 ≤ c₀ * n := by
    have := (le_div_iff₀ hm).mp hr2; linarith
  have hc₀ : 0 < c₀ := by
    have h1 : 0 < c₀ * n := lt_of_lt_of_le (by positivity) hmr
    by_contra hneg
    push Not at hneg
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hneg hn.le]
  set q := Real.sqrt c₀ with hq
  have hq0 : 0 < q := Real.sqrt_pos.mpr hc₀
  have hq2 : q ^ 2 = c₀ := Real.sq_sqrt hc₀.le
  set s := Real.sqrt (n * m) with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = n * m := Real.sq_sqrt (by positivity)
  have hsn : s ≤ n := by
    have h := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hmn hn.le)
    rwa [Real.sqrt_mul_self hn.le] at h
  -- the key inequality `m r³ s ≤ c₀^{3/2} n²`
  have hcube : (m * r ^ 2) ^ 3 ≤ (c₀ * n) ^ 3 := pow_le_pow_left₀ (by positivity) hmr 3
  have key2 : (m * r ^ 3 * s) ^ 2 ≤ (c₀ * q * n ^ 2) ^ 2 := by
    have e1 : (m * r ^ 3 * s) ^ 2 = n * (m * r ^ 2) ^ 3 := by rw [mul_pow, hs2]; ring
    have e2 : (c₀ * q * n ^ 2) ^ 2 = n * (c₀ * n) ^ 3 := by rw [mul_pow, mul_pow, hq2]; ring
    rw [e1, e2]; exact mul_le_mul_of_nonneg_left hcube hn.le
  have key : m * r ^ 3 * s ≤ c₀ * q * n ^ 2 :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp key2
  set W6 := 6 / ρ₀ + 1
  have hlin : 2 * (3 * r) / ρ₀ + 1 ≤ W6 * r := by
    have e : W6 * r = 2 * (3 * r) / ρ₀ + r := by simp only [W6]; field_simp; ring
    rw [e]; linarith
  have h1 : (2 * (3 * r) / ρ₀ + 1) ^ 2 ≤ W6 ^ 2 * r ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hlin 2
  have h2 : cardC * (r + 1) ≤ m * (2 * r) := mul_le_mul hC (by linarith) (by linarith) hm.le
  have hfirst : (1 / n) ^ 2 * (A * (2 * (3 * r) / ρ₀ + 1) ^ 2 * (cardC * (r + 1)))
      ≤ 2 * A * W6 ^ 2 * c₀ * q / s := by
    calc (1 / n) ^ 2 * (A * (2 * (3 * r) / ρ₀ + 1) ^ 2 * (cardC * (r + 1)))
        ≤ (1 / n) ^ 2 * (A * (W6 ^ 2 * r ^ 2) * (m * (2 * r))) := by
          gcongr
      _ = 2 * A * W6 ^ 2 * (m * r ^ 3 / n ^ 2) := by field_simp
      _ ≤ 2 * A * W6 ^ 2 * (c₀ * q / s) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ (by positivity) hs0]
          linarith
      _ = 2 * A * W6 ^ 2 * c₀ * q / s := by ring
  have hsecond : (1 / n) ^ 2 * (n * B) ≤ B / s := by
    rw [show (1 / n) ^ 2 * (n * B) = B / n by field_simp]
    exact div_le_div_of_nonneg_left hB hs0 hsn
  calc _ = (1 / n) ^ 2 * (A * (2 * (3 * r) / ρ₀ + 1) ^ 2 * (cardC * (r + 1)))
        + (1 / n) ^ 2 * (n * B) := by ring
    _ ≤ 2 * A * W6 ^ 2 * c₀ * q / s + B / s := add_le_add hfirst hsecond
    _ = _ := by ring

omit [DecidableEq U] in
/-- **Lemma B.1 (Leung 2022), rate form: `[B] ≲ (n mₙ)^{-1/2}`.** Under the hypotheses of
`abs_termB_le_grid`, if [the cluster radius is at least one](hyp:hr1) (the paper assumes
`rₙ > 1`), [`r² ≤ c₀ n/m`](hyp:hr2) (cells of side `2r` tiling a region of area `≍ n`),
[`0 < m ≤ n`](hyp:hm,hmn) and [at most `m` cells are occupied](hyp:hcells), then
`|[B]| ≤ C/√(n m)` with
`C = 2 · 2Kc(2Ψ₀ + Sψ) · (6/ρ₀ + 1)² c₀^{3/2} + K c Sψ`, `K = 2W₄²(2Y + Ψ₀)`,
`c = 4(1/ρ₀ + 1)(2/ρ₀ + 1)`. -/
theorem abs_termB_le_sqrt {ρ₀ : ℝ} (hρ : 0 < ρ₀) (r : ℝ) (hr : 0 < r) (pos : U → ℝ × ℝ)
    (hsep : ∀ i j, i ≠ j → ρ₀ ≤ dist (pos i) (pos j))
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (μ : U → (U → Bool) → ℝ) (Ymax : ℝ) (hY0 : 0 ≤ Ymax) (hY : ∀ k d, |μ k d| ≤ Ymax)
    (ψ : ℝ → ℝ) (Ψ₀ : ℝ) (hψ0 : ∀ s, 0 ≤ ψ s) (hψmax : ∀ s, ψ s ≤ Ψ₀) (hanti : Antitone ψ)
    (hψ : ∀ i (s : ℝ) (d d' : U → Bool), (∀ j ∈ ballU pos i s, d j = d' j) →
      |μ i d - μ i d'| ≤ ψ s)
    (Sψ : ℝ) (hS : ∀ N : ℕ, ∑ s ∈ Finset.range N, ((s : ℝ) + 1) * ψ (s / 6) ≤ Sψ)
    (m c₀ : ℝ) (hm : 0 < m) (hmn : m ≤ Fintype.card U) (hr1 : 1 ≤ r)
    (hr2 : r ^ 2 ≤ c₀ * Fintype.card U / m) (hcells : ((cells r pos).card : ℝ) ≤ m) :
    let K := 2 * (1 / p ^ 4 + 1 / (1 - p) ^ 4) ^ 2 * (2 * Ymax + Ψ₀)
    let c := 4 * (1 / ρ₀ + 1) * (2 / ρ₀ + 1)
    |termB p hp0 hp1 (gridClus r pos) (gridΓ r pos) μ|
      ≤ (2 * (2 * K * c * (2 * Ψ₀ + Sψ)) * (6 / ρ₀ + 1) ^ 2 * c₀ * Real.sqrt c₀ + K * c * Sψ)
          / Real.sqrt (Fintype.card U * m) := by
  intro K c
  have hW0 : 0 ≤ 1 / p ^ 4 + 1 / (1 - p) ^ 4 := by
    have : (0 : ℝ) < p ^ 4 := pow_pos hp0 _
    have : (0 : ℝ) < (1 - p) ^ 4 := pow_pos (by linarith) _
    positivity
  have hΨ : 0 ≤ Ψ₀ := (hψ0 0).trans (hψmax 0)
  have hK : 0 ≤ K := by positivity
  have hc : 0 ≤ c := by positivity
  have hS0 : 0 ≤ Sψ := by simpa using hS 0
  refine (abs_termB_le_grid hρ r hr pos hsep p hp0 hp1 μ Ymax hY0 hY ψ Ψ₀ hψ0 hψmax hanti hψ
    Sψ hS).trans (le_of_eq_of_le ?_ (rateB_le hρ hm hmn hr1 hr2
      (A := 2 * K * c * (2 * Ψ₀ + Sψ)) (B := K * c * Sψ) (by positivity) (by positivity)
      (Nat.cast_nonneg _) hcells))
  ring

end ExperimentLib.Leung

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.Leung

@[deprecated (since := "2026-12-13")] alias leung_lemmaB1_grid := abs_termB_le_grid
@[deprecated (since := "2026-12-13")] alias leung_lemmaB1 := abs_termB_le_sqrt

end ExperimentLib.Leung
