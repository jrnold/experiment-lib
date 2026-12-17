/-
Faridani & Leung (arXiv 2609.08335 v1): counterexamples and non-vacuity witnesses. All
configurations are on the line `ℝ`.

* `zbias_counterexample` (eq. `Zbias`): with `c = γ = 1`, `r = 1` and annulus `Δ = {1/2}`, an
  outcome satisfying Assumption 1 has `|μ(X₁, 𝐒) − μ(X₁, {X₁})| = 5/3 > 1 = c·r^{−γ}` for a
  realization in which both proto-sites are potential sites and treated. A treated site at
  distance `1.1 > r` from `X₁` is only `0.6` from a unit in `X₁`'s annulus. The corrected radius
  `r − sup Δ = 1/2` gives `c(r − sup Δ)^{−γ} = 2 ≥ 5/3` (`abs_thetaHat_sub_le`).
* `witness_bias`: the same configuration satisfies every hypothesis of `abs_bias_le_rpow` at
  once, so the corrected Theorem 1 bound is not vacuous.
* `bTilde_neg`, `bPaper_neg`, `E_sigmaOracle_lt_var` (Theorem 4): three proto-sites at
  `0, 3/2, 3` with `r = 1` and `τ = (1, −2, 1)` give `B̃ = −2/9` and `ℬₙ = −8/9`, so the oracle
  variance estimator underestimates `Var(θ̂* | 𝒳ₙ)` for every `p`.
* `lprod_ratio_unbounded` (proof of Lemma B.3, `|S| = 3`): for every `K` there are three
  proto-sites pairwise more than `r` apart with `Nᵢ/(Nᵢ − mᵢⱼ − mᵢₖ) = 2K + 1`, while each pairwise
  ratio `Nᵢ/(Nᵢ − mᵢⱼ)` stays at most `2`. Bounds on the pairwise ratios (Lemma B.2) therefore do
  not bound the three-site ratios the proof uses. Lemma B.3 itself holds
  (`prod_mul_Pr_allPotential_le`).
* `lNm_ratio_unbounded` (Lemma B.2): on a unit grid, an end site `i` and a site just beyond `r`
  give `Nᵢ/(Nᵢ − mᵢⱼ) = Nᵢ`, unbounded as the grid grows.
* `ptSpillover_stepY_id`: the Step 1 outcome of Theorem 2 satisfies Assumption 1 with `c = 2^γ`
  (`stepY_spillover`); `stepY_not_spillover` is the failure for `c < 2`, `γ = 1`.

See `docs/notes/faridani-leung-proof-check.md`.
-/
module

public import ExperimentLib.Papers.FaridaniLeung.Variance
public import ExperimentLib.Papers.FaridaniLeung.Bias
public import ExperimentLib.Papers.FaridaniLeung.Minimax
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib.FaridaniLeung

namespace ExperimentLib.FaridaniLeungWitness

/-! ### Eq. `Zbias` uses the wrong radius -/

/-- [Proto-sites at `0` and `11/10`](goal). -/
noncomputable def zX : Fin 2 → ℝ := ![0, 11 / 10]

/-- [Two units, at `1/2` and `3/5`](goal): each lies in one site's annulus `{1/2}`. -/
noncomputable def zξ : Fin 2 → ℝ := ![1 / 2, 3 / 5]

/-- [Unit masses one](goal). -/
def zη : Fin 2 → ℝ := fun _ => 1

/-- [The annulus radii `Δ = {1/2}`](goal). -/
noncomputable def zΔ : Set ℝ := {1 / 2}

/-- [The outcome `−5/3·1{exactly one of the two sites is treated}`](goal), the same for
[both units](hyp:_u), as a function of [the treated set](hyp:T). -/
noncomputable def zY (_u : Fin 2) (T : Finset (Fin 2)) : ℝ :=
  if ((0 : Fin 2) ∈ T ↔ (1 : Fin 2) ∈ T) then 0 else -(5 / 3)

lemma zY_congr (u : Fin 2) {T T' : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ T ↔ (0 : Fin 2) ∈ T')
    (h1 : (1 : Fin 2) ∈ T ↔ (1 : Fin 2) ∈ T') : zY u T = zY u T' := by
  unfold zY
  simp only [h0, h1]

lemma abs_zY_sub_le (u : Fin 2) (T T' : Finset (Fin 2)) : |zY u T - zY u T'| ≤ 5 / 3 := by
  unfold zY
  split_ifs <;> norm_num

lemma dist_zξ_zX_le (u j : Fin 2) : dist (zξ u) (zX j) ≤ 3 / 5 := by
  rw [Real.dist_eq, abs_le]
  fin_cases u <;> fin_cases j <;> norm_num [zξ, zX]

/-- [The outcome satisfies Assumption 1 with `c = γ = 1`](goal). -/
lemma spillover_zY : Spillover zξ zX zY 1 1 := by
  intro u s hs T T' hagree
  rw [Real.rpow_neg_one, one_mul]
  by_cases hs' : 3 / 5 ≤ s
  · rw [zY_congr u (hagree 0 ((dist_zξ_zX_le u 0).trans hs'))
      (hagree 1 ((dist_zξ_zX_le u 1).trans hs')), sub_self, abs_zero]
    positivity
  · have h := inv_anti₀ hs (le_of_lt (lt_of_not_ge hs'))
    refine (abs_zY_sub_le u T T').trans ?_
    norm_num at h ⊢
    exact h

lemma nbhd_zX (i : Fin 2) : nbhd zX 1 i = {i} := by
  ext j
  rw [mem_nbhd, Finset.mem_singleton, Real.dist_eq]
  fin_cases i <;> fin_cases j <;> norm_num [zX, abs_le]

lemma isPotential_zX (θ : Ranking (Fin 2)) (i : Fin 2) : IsPotential zX 1 θ i := by
  rw [isPotential_iff, nbhd_zX]
  intro j hj
  rw [Finset.mem_singleton] at hj
  subst hj
  exact lt_irrefl _

lemma annMean_zero (T : Finset (Fin 2)) : annMean zξ zη zΔ zX zY 0 T = zY 0 T := by
  unfold annMean annW
  simp only [Fin.sum_univ_two, zΔ, zη, Set.indicator, Set.mem_singleton_iff, Real.dist_eq,
    zξ, zX]
  norm_num

lemma treated_all (θ : Ranking (Fin 2)) : treated zX 1 (θ, fun _ => true) = univ := by
  ext j
  simp [treated, isPotential_zX]

/-- **Eq. `Zbias` fails.** [The outcome satisfies Assumption 1 with `c = γ = 1`, every
proto-site is a potential site, and when both are treated the contamination of `μ(X₁, 𝐒)` is
`5/3`, more than `c·r^{−γ} = 1` with `r = 1`](goal). -/
theorem zbias_counterexample :
    Spillover zξ zX zY 1 1 ∧ (∀ θ i, IsPotential zX 1 θ i) ∧
      ∀ θ : Ranking (Fin 2), 1 * (1 : ℝ) ^ (-(1 : ℝ)) <
        |annMean zξ zη zΔ zX zY 0 (treated zX 1 (θ, fun _ => true))
          - annMean zξ zη zΔ zX zY 0 {0}| := by
  refine ⟨spillover_zY, isPotential_zX, fun θ => ?_⟩
  rw [treated_all, annMean_zero, annMean_zero]
  unfold zY
  simp only [Finset.mem_univ, Finset.mem_singleton, iff_true, if_true]
  norm_num

/-! ### The variance estimator is not conservative at finite `n` -/

/-- [Proto-sites at `0, 3/2, 3`](goal). -/
noncomputable def bX : Fin 3 → ℝ := ![0, 3 / 2, 3]

/-- [Treated means `(1, −2, 1)`](goal). -/
noncomputable def bμ1 : Fin 3 → ℝ := ![1, -2, 1]

/-- [Control means zero](goal). -/
def bμ0 : Fin 3 → ℝ := fun _ => 0

/-- [`B̃ = −2/9`](goal): the kernel `1{‖Xᵢ − Xⱼ‖ ≤ 2}` links the middle site to both ends, and
`τ = (1, −2, 1)` puts negative weight on those links. -/
theorem bTilde_neg : bTilde bX 1 bμ1 bμ0 = -(2 / 9) := by
  unfold bTilde tauBar kern
  simp only [Fin.sum_univ_three, bX, bμ1, bμ0, Real.dist_eq, Fintype.card_fin,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  norm_num [abs_le]

/-- [The paper's off-diagonal `ℬₙ = −8/9`](goal) in the same configuration. -/
theorem bPaper_neg : bPaper bX 1 bμ1 bμ0 = -(8 / 9) := by
  have h := bTilde_eq (X := bX) (r := 1) (by norm_num) bμ1 bμ0
  rw [bTilde_neg] at h
  have hd : (1 / (Fintype.card (Fin 3) : ℝ)) ^ 2 * ∑ i, (bμ1 i - bμ0 i - tauBar bμ1 bμ0) ^ 2
      = 6 / 9 := by
    unfold tauBar
    simp only [Fin.sum_univ_three, bμ1, bμ0, Fintype.card_fin, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    norm_num
  linarith

/-- **No finite conservativeness.** For [`0 < p < 1`](hyp:hp0,hp1), [the oracle variance
estimator's mean is `Var(θ̂* | 𝒳ₙ) − 2/9`, strictly below the variance](goal). -/
theorem E_sigmaOracle_lt_var {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (flDesign (Fin 3) p hp0.le hp1.le).E (sigmaOracle bX 1 p bμ1 bμ0)
      < (flDesign (Fin 3) p hp0.le hp1.le).Var (thetaStar bX 1 p bμ1 bμ0) := by
  rw [E_sigmaOracle (by norm_num) hp0 hp1, bTilde_neg]
  linarith

/-! ### Lemma `lprod`: the three-site ratio is unbounded -/

/-- [Positions for the three-site configuration with `K` points in each lens](goal), for [a
lens size](hyp:K): `i` at `0`, `j` at `3/2`, `k` at `−3/2`, and `K` distinct points in each of
`[3/4, 7/8)` and `(−7/8, −3/4]`. With `r = 1` the lenses `B(Xᵢ, 1) ∩ B(Xⱼ, 1)` and
`B(Xᵢ, 1) ∩ B(Xₖ, 1)` cover all of `B(Xᵢ, 1) ∩ 𝒳ₙ` except `i` itself. All distance comparisons
are strict, so nearby configurations behave the same. -/
noncomputable def lX (K : ℕ) : Fin 3 ⊕ (Fin K ⊕ Fin K) → ℝ
  | Sum.inl a => ![0, 3 / 2, -(3 / 2)] a
  | Sum.inr (Sum.inl m) => 3 / 4 + (m : ℝ) / (8 * (K + 1))
  | Sum.inr (Sum.inr m) => -(3 / 4 + (m : ℝ) / (8 * (K + 1)))

lemma lens_bounds (K : ℕ) (m : Fin K) :
    0 ≤ (m : ℝ) / (8 * (K + 1)) ∧ (m : ℝ) / (8 * (K + 1)) ≤ 1 / 8 := by
  have hm : (m : ℝ) ≤ K := by exact_mod_cast m.isLt.le
  have hK : (0 : ℝ) < 8 * (K + 1) := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hK]
  linarith

lemma card_filter_lX {K : ℕ} (P : Fin 3 ⊕ (Fin K ⊕ Fin K) → Prop) [DecidablePred P] :
    ((univ.filter P).card : ℝ)
      = ∑ a : Fin 3, (if P (Sum.inl a) then 1 else 0)
        + ∑ m : Fin K, (if P (Sum.inr (Sum.inl m)) then 1 else 0)
        + ∑ m : Fin K, (if P (Sum.inr (Sum.inr m)) then 1 else 0) := by
  rw [Finset.card_filter]
  push_cast
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]

lemma sum_ite_const_one {K : ℕ} (P : Fin K → Prop) [DecidablePred P] (h : ∀ m, P m) :
    ∑ m : Fin K, (if P m then (1 : ℝ) else 0) = K := by
  simp [h]

lemma sum_ite_const_zero {K : ℕ} (P : Fin K → Prop) [DecidablePred P] (h : ∀ m, ¬ P m) :
    ∑ m : Fin K, (if P m then (1 : ℝ) else 0) = 0 := by
  simp [h]

/-- [In the configuration `lX K` with `r = 1`, `Nᵢ = 2K + 1`, `mᵢⱼ = mᵢₖ = K`](goal), for [any
lens size](hyp:K), where `i, j, k` are the proto-sites at `0, 3/2, −3/2`. -/
lemma lX_counts (K : ℕ) :
    (nCount (lX K) 1 (Sum.inl 0) : ℝ) = 2 * K + 1 ∧
      (mCount (lX K) 1 (Sum.inl 0) (Sum.inl 1) : ℝ) = K ∧
      (mCount (lX K) 1 (Sum.inl 0) (Sum.inl 2) : ℝ) = K := by
  have hb := lens_bounds K
  -- distances from the three proto-sites to the lens points
  have hA : ∀ m : Fin K, |(0 : ℝ) - (3 / 4 + (m : ℝ) / (8 * (K + 1)))| ≤ 1 := fun m => by
    rw [abs_le]; constructor <;> linarith [(hb m).1, (hb m).2]
  have hB : ∀ m : Fin K, |(0 : ℝ) - -(3 / 4 + (m : ℝ) / (8 * (K + 1)))| ≤ 1 := fun m => by
    rw [abs_le]; constructor <;> linarith [(hb m).1, (hb m).2]
  have hC : ∀ m : Fin K, |(3 / 2 : ℝ) - (3 / 4 + (m : ℝ) / (8 * (K + 1)))| ≤ 1 := fun m => by
    rw [abs_le]; constructor <;> linarith [(hb m).1, (hb m).2]
  have hD : ∀ m : Fin K, ¬ |(3 / 2 : ℝ) - -(3 / 4 + (m : ℝ) / (8 * (K + 1)))| ≤ 1 := fun m => by
    rw [abs_le]; intro h; linarith [(hb m).1, h.2]
  have hE : ∀ m : Fin K, ¬ |-(3 / 2 : ℝ) - (3 / 4 + (m : ℝ) / (8 * (K + 1)))| ≤ 1 := fun m => by
    rw [abs_le]; intro h; linarith [(hb m).1, h.1]
  have hF : ∀ m : Fin K, |-(3 / 2 : ℝ) - -(3 / 4 + (m : ℝ) / (8 * (K + 1)))| ≤ 1 := fun m => by
    rw [abs_le]; constructor <;> linarith [(hb m).1, (hb m).2]
  refine ⟨?_, ?_, ?_⟩
  · unfold nCount nbhd
    rw [card_filter_lX, Fin.sum_univ_three]
    simp only [lX, Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hA, hB, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_num [abs_le]
    ring
  · unfold mCount nbhd
    rw [← Finset.filter_and, card_filter_lX, Fin.sum_univ_three]
    simp only [lX, Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hA, hC, hD, and_self, and_false, if_true, if_false,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Finset.sum_const_zero, add_zero]
    norm_num [abs_le]
  · unfold mCount nbhd
    rw [← Finset.filter_and, card_filter_lX, Fin.sum_univ_three]
    simp only [lX, Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hB, hE, hF, and_self, and_false, if_true, if_false,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Finset.sum_const_zero, add_zero]
    norm_num [abs_le]

/-- **The proof of Lemma `lprod` (`|S| = 3`) does not give `O(1)`.** For [every lens size
`K`](hyp:K), the proto-sites `i, j, k` at `0, 3/2, −3/2` are pairwise more than `r = 1` apart,
[the three-site ratio `Nᵢ/(Nᵢ − mᵢⱼ − mᵢₖ)` equals `2K + 1`, while both pairwise ratios
`Nᵢ/(Nᵢ − mᵢⱼ)`, `Nᵢ/(Nᵢ − mᵢₖ)` (the ones Lemma `lNm` bounds) are at most `2`](goal). -/
theorem lprod_ratio_unbounded (K : ℕ) :
    1 < dist (lX K (Sum.inl 0)) (lX K (Sum.inl 1)) ∧
      1 < dist (lX K (Sum.inl 0)) (lX K (Sum.inl 2)) ∧
      1 < dist (lX K (Sum.inl 1)) (lX K (Sum.inl 2)) ∧
      (nCount (lX K) 1 (Sum.inl 0) : ℝ) /
          (nCount (lX K) 1 (Sum.inl 0) - mCount (lX K) 1 (Sum.inl 0) (Sum.inl 1)
            - mCount (lX K) 1 (Sum.inl 0) (Sum.inl 2)) = 2 * K + 1 ∧
      (nCount (lX K) 1 (Sum.inl 0) : ℝ) /
          (nCount (lX K) 1 (Sum.inl 0) - mCount (lX K) 1 (Sum.inl 0) (Sum.inl 1)) ≤ 2 ∧
      (nCount (lX K) 1 (Sum.inl 0) : ℝ) /
          (nCount (lX K) 1 (Sum.inl 0) - mCount (lX K) 1 (Sum.inl 0) (Sum.inl 2)) ≤ 2 := by
  obtain ⟨hN, hj, hk⟩ := lX_counts K
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (simp only [lX, Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; norm_num [lt_abs]; done)
  · rw [hN, hj, hk]
    ring_nf
  · rw [hN, hj, div_le_iff₀ (by linarith)]
    linarith
  · rw [hN, hk, div_le_iff₀ (by linarith)]
    linarith

/-! ### Lemma B.2 fails at the boundary -/

/-- [A unit grid `0, 1, …, 2m + 1` of proto-sites](goal), for [a half-width](hyp:m): density one
on an interval. -/
noncomputable def gX (m : ℕ) : Fin (2 * m + 2) → ℝ := fun k => (k : ℕ)

lemma card_filter_le (m N : ℕ) (h : m < N) :
    ((univ : Finset (Fin N)).filter fun k : Fin N => k.val ≤ m).card = m + 1 := by
  rw [← Finset.card_map Fin.valEmbedding]
  have : ((univ : Finset (Fin N)).filter fun k : Fin N => k.val ≤ m).map Fin.valEmbedding
      = Finset.range (m + 1) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩; omega
    · intro hx; exact ⟨⟨x, by omega⟩, by simp; omega, rfl⟩
  rw [this, Finset.card_range]

lemma card_filter_Icc (m N : ℕ) (h : m < N) :
    ((univ : Finset (Fin N)).filter fun k : Fin N => 1 ≤ k.val ∧ k.val ≤ m).card = m := by
  rw [← Finset.card_map Fin.valEmbedding]
  have : ((univ : Finset (Fin N)).filter fun k : Fin N => 1 ≤ k.val ∧ k.val ≤ m).map
      Fin.valEmbedding = Finset.Icc 1 m := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Icc]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [this, Nat.card_Icc]
  omega

/-- **Lemma B.2 fails at the boundary.** On [the unit grid `gX m`](hyp:m) with
`r = m + 1/2`, the end site `i = 0` and the site `j = m + 1` are [more than `r` apart, and
`Nᵢ/(Nᵢ − mᵢⱼ) = m + 1 = Nᵢ`](goal): the ball of `j` covers every proto-site of `i`'s ball except
`i` itself. Random proto-sites with a density bounded away from zero produce such local
configurations near the end of an interval (and near a corner of aperture at most `120°` in the
plane) with `Nᵢ → ∞`, so the a.s. `O(1)` bound of Lemma B.2 fails. -/
theorem lNm_ratio_unbounded (m : ℕ) :
    (m : ℝ) + 1 / 2 < dist (gX m 0) (gX m ⟨m + 1, by omega⟩) ∧
      (nCount (gX m) (m + 1 / 2) 0 : ℝ) /
          (nCount (gX m) (m + 1 / 2) 0 - mCount (gX m) (m + 1 / 2) 0 ⟨m + 1, by omega⟩)
        = m + 1 := by
  have hN : nCount (gX m) (m + 1 / 2) 0 = m + 1 := by
    unfold nCount nbhd
    have : (univ.filter fun k => dist (gX m 0) (gX m k) ≤ (m : ℝ) + 1 / 2)
        = univ.filter (fun k : Fin (2 * m + 2) => k.val ≤ m) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, gX, Fin.val_zero,
        Nat.cast_zero, Real.dist_eq, zero_sub, abs_neg, Nat.abs_cast]
      constructor
      · intro h; by_contra hc; push_neg at hc
        have : ((m + 1 : ℕ) : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hc
        push_cast at this; linarith
      · intro h; have : (k.val : ℝ) ≤ m := by exact_mod_cast h
        linarith
    rw [this]
    exact card_filter_le m (2 * m + 2) (by omega)
  have hM : mCount (gX m) (m + 1 / 2) 0 ⟨m + 1, by omega⟩ = m := by
    unfold mCount nbhd
    have : ((univ.filter fun k => dist (gX m 0) (gX m k) ≤ (m : ℝ) + 1 / 2) ∩
        (univ.filter fun k => dist (gX m ⟨m + 1, by omega⟩) (gX m k) ≤ (m : ℝ) + 1 / 2))
        = univ.filter (fun k : Fin (2 * m + 2) => 1 ≤ k.val ∧ k.val ≤ m) := by
      ext k
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, gX,
        Fin.val_zero, Nat.cast_zero, Real.dist_eq, zero_sub, abs_neg, Nat.abs_cast]
      push_cast
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [abs_le]
      constructor
      · rintro ⟨h1, h2, h3⟩
        constructor
        · by_contra hc; push_neg at hc
          have : k.val = 0 := by omega
          rw [this] at h3; push_cast at h3; linarith
        · by_contra hc; push_neg at hc
          have : ((m + 1 : ℕ) : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hc
          push_cast at this; linarith
      · rintro ⟨h1, h2⟩
        have e1 : (1 : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast h1
        have e2 : (k.val : ℝ) ≤ m := by exact_mod_cast h2
        refine ⟨by linarith, by linarith, by linarith⟩
    rw [this]
    exact card_filter_Icc m (2 * m + 2) (by omega)
  refine ⟨?_, ?_⟩
  · simp only [gX, Fin.val_zero, Nat.cast_zero, Real.dist_eq, zero_sub, abs_neg]
    push_cast
    rw [abs_of_pos (by positivity)]
    linarith
  · rw [hN, hM]
    push_cast
    ring

/-! ### Non-vacuity -/

/-- **The corrected Theorem 1 bound is not vacuous.** In the configuration of
`zbias_counterexample` with `p = 1/2`, [Assumption 1 holds with `c = γ = 1`, the annulus lies
within `δ = 1/2 = r/2`, the masses are nonnegative, and `E|θ̂ − θ̂*| ≤ 2^{γ+1}c·r^{−γ} = 4`](goal).
-/ theorem witness_bias :
    Spillover zξ zX zY 1 1 ∧ (∀ t ∈ zΔ, t ≤ 1 / 2) ∧ (1 / 2 : ℝ) ≤ 1 / 2 ∧ (∀ u, 0 ≤ zη u) ∧
      (flDesign (Fin 2) (1 / 2) (by norm_num) (by norm_num)).E (fun ω =>
        |thetaHat zX 1 (1 / 2) zξ zη zΔ zY ω
          - thetaStar zX 1 (1 / 2) (fun i => annMean zξ zη zΔ zX zY i {i})
              (fun i => annMean zξ zη zΔ zX zY i ∅) ω|) ≤ 4 := by
  have hΔ : ∀ t ∈ zΔ, t ≤ 1 / 2 := fun t ht => le_of_eq ht
  have hη : ∀ u, 0 ≤ zη u := fun _ => zero_le_one
  refine ⟨spillover_zY, hΔ, le_rfl, hη, ?_⟩
  have h := abs_bias_le_rpow (ι := Fin 2) (r := 1) (γ := 1) (c := 1) (p := 1 / 2) (δ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) spillover_zY hΔ (by norm_num) hη
    (by norm_num) (by norm_num)
  simpa [Real.rpow_one] using h.trans (by norm_num [Real.rpow_one])

/-- **Theorem 2, Step 1, repaired, is not vacuous.** On the line with `k = id`, [the Step 1
outcome with `h = 1`, `γ = 1` satisfies Assumption 1 with `c = 2^γ = 2`](goal). -/
theorem ptSpillover_stepY_id : PtSpillover (stepY (fun x : ℝ => x) 1 1) 2 1 :=
  stepY_spillover (by norm_num) (by norm_num) (fun x => by simp) (by norm_num)

end ExperimentLib.FaridaniLeungWitness

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.FaridaniLeungWitness

@[deprecated (since := "2026-12-13")] alias witness_step1 := ptSpillover_stepY_id

end ExperimentLib.FaridaniLeungWitness
