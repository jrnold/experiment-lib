/-
M13h: Theorem SA(a) of Leung (2022), Section 7, as a limit statement under α-mixing.

Theorem SA(a) says `E σ̃̂² → σ̃²`, where

  `σ̃̂² = (1/n) ∑ᵢ∑ⱼ Aᵢⱼ (Z̃ᵢ − ν)(Z̃ⱼ − ν)`   and   `σ̃² = lim Var(n^{-1/2} ∑ Z̃ᵢ)`

(Assumption SA.2(b)), for `α`-mixing conditional means `Z̃ᵢ = E[Zᵢ | potential outcomes]` with a
common mean `ν` (SA.2(a)). The finite-range version is `integral_hac_eq_of_cover` (exact
unbiasedness once `A` covers the dependence range).

* `depA_gridΓ_of_dist_le`: the lower sandwich of eq. (A.1), `Aᵢⱼ = 1` whenever `ρᵢⱼ ≤ κ = r/2`.
* `decay_tail_sum_le`: on a `ρ₀`-separated set, `∑_{k : ρ(i,k) > κ} α̃(ρ(i,k)) ≤ c T` whenever
  `∑_{s ≥ ⌊κ⌋} (s + 1) α̃(s) ≤ T`.
* `abs_sigmaTilde_sub_le` (finite sample): if `A` is `1` within `κ` and `[0, 1]`-valued,
  `|E σ̃̂² − E[(1/n)(∑ (Z̃ᵢ − ν))²]| ≤ 4B² c T`, with `B` the bound on `|Z̃ᵢ − ν|` and `T` the
  tail of `∑ (s+1) α̃(s)` beyond `κ`. Only mixing between *single* units is used: the covariance
  `|Cov(Z̃ᵢ, Z̃ₖ)| ≤ 4 α̃(ρᵢₖ) B²` is PaperLib's Ibragimov inequality
  (`abs_cov_comp_le_of_mixing`).
* `tendsto_integral_hac_of_mixing`: if `κₙ → ∞` and SA.2(b) holds, then `E σ̃̂² → σ̃²`.
* `var_hac_le_of_mixing`, `var_hac_le_of_separated_mixing`: Theorem SA(b) under α-mixing of
  pairs, `Var σ̃̂² ≤ 16 B⁴ c² Λ n/m²` (Ibragimov's inequality for `Cov(XᵢXⱼ, XₖXₗ)`).
* `isBigO_var_hac_of_mixing`, `isBigO_var_hac_paperRate_of_mixing`: `Var σ̃̂² = O(n/mₙ²)`, and
  the paper's `O(n²/mₙ³)` when `mₙ ≤ n`.

**The hypothesis `κₙ → ∞` is necessary and missing from the paper.** The paper assumes only
`mₙ → ∞`. On the grid `κₙ = rₙ/2 ≍ √(n/mₙ)`, so `κₙ → ∞` is `mₙ = o(n)`. With bounded clusters
the kernel misses covariances at distances beyond `3rₙ`, and (a) fails:
`LeungSuperpopReach.lean` (`hac_unbiased_fails_of_fixed_kappa`) gives a finite-range process with
`mₙ = 4^{q+2} → ∞`, `rₙ = 2`, for which `E σ̃̂² = 1/4` at every stage while `σ̃² = 1/2`.
-/
module

public import ExperimentLib.Papers.Leung2022.LeungSuperpop

@[expose] public section

open scoped BigOperators
open Finset MeasureTheory ProbabilityTheory Filter Topology
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Leung

/-! ### The lower sandwich of eq. (A.1) -/

/-- **The lower kernel bound of eq. (A.1).** On the grid with exposure radius `κ = r/2`,
[units within `r/2` of each other](hyp:h) watch a common cluster, so `Aᵢⱼ = 1`. -/
theorem depA_gridΓ_of_dist_le {U : Type*} [Fintype U] (r : ℝ) (hr : 0 ≤ r)
    (pos : U → ℝ × ℝ) (i j : U) (h : dist (pos i) (pos j) ≤ r / 2) :
    depA (gridΓ r pos) i j = 1 := by
  have hnd : ¬ Disjoint (gridΓ r pos i) (gridΓ r pos j) := by
    rw [Finset.not_disjoint_iff]
    refine ⟨gridClus r pos j, ?_, ?_⟩
    · exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · exact Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; linarith⟩)
  unfold depA
  simp only [hnd, ↓reduceIte]

/-! ### Tails of decay sums -/

section Tail

variable {U : Type*} [Fintype U]

/-- **Decay tails on a separated set.** For [`α̃ ≥ 0`](hyp:hα0) [nonincreasing](hyp:hanti) with
[`∑_{⌊κ⌋ ≤ s < N} (s + 1) α̃(s) ≤ T` for all `N`](hyp:hT), the units farther than `κ` from `i`
contribute `∑_{ρ(i,k) > κ} α̃(ρ(i,k)) ≤ 4(1/ρ₀ + 1)(2/ρ₀ + 1) T`. -/
theorem decay_tail_sum_le {ρ₀ : ℝ} (hρ : 0 < ρ₀) (pos : U → ℝ × ℝ)
    (hsep : ∀ i j, i ≠ j → ρ₀ ≤ dist (pos i) (pos j)) (α : ℝ → ℝ) (hα0 : ∀ s, 0 ≤ α s)
    (hanti : Antitone α) (κ T : ℝ)
    (hT : ∀ N : ℕ, ∑ s ∈ Finset.Ico ⌊κ⌋₊ N, ((s : ℝ) + 1) * α s ≤ T) (i : U) :
    ∑ k ∈ univ.filter (fun k => κ < dist (pos i) (pos k)), α (dist (pos i) (pos k))
      ≤ 4 * (1 / ρ₀ + 1) * (2 / ρ₀ + 1) * T := by
  classical
  set c := 4 * (1 / ρ₀ + 1) * (2 / ρ₀ + 1)
  have hc : 0 ≤ c := by positivity
  set ring : U → ℕ := fun j => ⌊dist (pos i) (pos j)⌋₊
  set K := ⌊κ⌋₊
  set N := (Finset.univ.sup ring) + 1
  set G := univ.filter (fun k => K ≤ ring k)
  have h1 : ∑ k ∈ univ.filter (fun k => κ < dist (pos i) (pos k)), α (dist (pos i) (pos k))
      ≤ ∑ k ∈ G, α (ring k : ℝ) := by
    refine (Finset.sum_le_sum fun k _ => hanti (Nat.floor_le dist_nonneg)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => hα0 _)
    have hk' := (Finset.mem_filter.mp hk).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.floor_le_floor hk'.le⟩
  have h2 : ∑ k ∈ G, α (ring k : ℝ)
      = ∑ s ∈ Finset.Ico K N, ((G.filter fun k => ring k = s).card : ℝ) * α s := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := G) (t := Finset.Ico K N) (g := ring)
      (fun k hk => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hk).2,
        Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ k))⟩)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
  have h3 : ∀ s : ℕ, ((G.filter fun k => ring k = s).card : ℝ) ≤ c * ((s : ℝ) + 1) := by
    intro s
    set F := G.filter fun k => ring k = s
    rw [← card_image_pos pos (injective_of_sep hρ pos hsep) F]
    refine ExperimentLib.Deps.card_annulus_le (x := pos i) hρ (Nat.cast_nonneg s)
      (sep_image pos hsep F) ?_
    intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have hs := (Finset.mem_filter.mp hj).2
    have hd : 0 ≤ dist (pos i) (pos j) := dist_nonneg
    constructor
    · rw [← hs]; exact Nat.floor_le hd
    · rw [← hs]; exact Nat.lt_floor_add_one _
  refine h1.trans (h2 ▸ ?_)
  calc ∑ s ∈ Finset.Ico K N, ((G.filter fun k => ring k = s).card : ℝ) * α s
      ≤ ∑ s ∈ Finset.Ico K N, c * ((s : ℝ) + 1) * α s :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (h3 s) (hα0 _)
    _ = c * ∑ s ∈ Finset.Ico K N, ((s : ℝ) + 1) * α s := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
    _ ≤ c * T := mul_le_mul_of_nonneg_left (hT N) hc

/-- The finite tails of a summable nonnegative sequence are bounded by its shifted sum:
`∑_{K ≤ s < N} f s ≤ ∑' s, f (s + K)`. -/
lemma sum_Ico_le_tsum_shift (f : ℕ → ℝ) (hf0 : ∀ s, 0 ≤ f s) (hf : Summable f) (K N : ℕ) :
    ∑ s ∈ Finset.Ico K N, f s ≤ ∑' s, f (s + K) := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hs : Summable fun s => f (s + K) := (summable_nat_add_iff K).mpr hf
  calc ∑ k ∈ Finset.range (N - K), f (K + k) = ∑ k ∈ Finset.range (N - K), f (k + K) :=
        Finset.sum_congr rfl fun k _ => by rw [add_comm]
    _ ≤ ∑' s, f (s + K) := hs.sum_le_tsum _ fun s _ => hf0 _

end Tail

/-! ### Theorem SA(a), finite sample -/

section Fixed

variable {U : Type*} [Fintype U] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
  [IsProbabilityMeasure P]

/-- **Theorem SA(a), finite-sample form under α-mixing.** Let [`Z`](hyp:Z) be
[measurable](hyp:hZ) with [`|Zᵢ − ν| ≤ B`](hyp:hB), [common mean `ν`](hyp:hmean) (SA.2(a)),
on [`ρ₀`-separated units](hyp:hsep), and [α-mixing between single units](hyp:hmix) with
[coefficient `α̃(ρ)`](hyp:hα0,hanti). If [the kernel is in `[0, 1]`](hyp:hA0,hA1) and
[equal to `1` within `κ`](hyp:hcover) (the lower sandwich of eq. (A.1)), and
[`∑_{⌊κ⌋ ≤ s < N} (s + 1) α̃(s) ≤ T`](hyp:hT), then
`|E σ̃̂² − E[(1/n)(∑ᵢ (Zᵢ − ν))²]| ≤ 4B² · 4(1/ρ₀ + 1)(2/ρ₀ + 1) T`. -/
theorem abs_sigmaTilde_sub_le (Z : U → Ω → ℝ) (hZ : ∀ i, Measurable (Z i)) (ν B : ℝ)
    (hB0 : 0 ≤ B) (hB : ∀ i ω, |Z i ω - ν| ≤ B) (hmean : ∀ i, ∫ ω, Z i ω - ν ∂P = 0)
    {ρ₀ : ℝ} (hρ : 0 < ρ₀) (pos : U → ℝ × ℝ) (hsep : ∀ i j, i ≠ j → ρ₀ ≤ dist (pos i) (pos j))
    (α : ℝ → ℝ) (hα0 : ∀ s, 0 ≤ α s) (hanti : Antitone α)
    (hmix : ∀ i k (S T : Set ℝ), MeasurableSet S → MeasurableSet T →
      |P.real (Z i ⁻¹' S ∩ Z k ⁻¹' T) - P.real (Z i ⁻¹' S) * P.real (Z k ⁻¹' T)|
        ≤ α (dist (pos i) (pos k)))
    (A : U → U → ℝ) (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1) (κ : ℝ)
    (hcover : ∀ i j, dist (pos i) (pos j) ≤ κ → A i j = 1) (T : ℝ)
    (hT : ∀ N : ℕ, ∑ s ∈ Finset.Ico ⌊κ⌋₊ N, ((s : ℝ) + 1) * α s ≤ T) :
    |∫ ω, 1 / (Fintype.card U : ℝ) * ∑ i, ∑ j, A i j * ((Z i ω - ν) * (Z j ω - ν)) ∂P
        - ∫ ω, 1 / (Fintype.card U : ℝ) * (∑ i, (Z i ω - ν)) ^ 2 ∂P|
      ≤ 4 * B ^ 2 * (4 * (1 / ρ₀ + 1) * (2 / ρ₀ + 1) * T) := by
  set c := 4 * (1 / ρ₀ + 1) * (2 / ρ₀ + 1)
  have hc : 0 ≤ c := by positivity
  have hT0 : 0 ≤ T := by simpa using hT 0
  set X : U → Ω → ℝ := fun i ω => Z i ω - ν
  have hX : ∀ i, Measurable (X i) := fun i => (hZ i).sub_const ν
  have hXB : ∀ i ω, |X i ω| ≤ B := hB
  set m : U → U → ℝ := fun i j => ∫ ω, X i ω * X j ω ∂P
  -- the two expectations as sums of second moments
  have hE1 : ∫ ω, 1 / (Fintype.card U : ℝ) * ∑ i, ∑ j, A i j * ((Z i ω - ν) * (Z j ω - ν)) ∂P
      = 1 / (Fintype.card U : ℝ) * ∑ i, ∑ j, A i j * m i j := by
    rw [integral_const_mul]
    congr 1
    exact integral_quadForm P X hX B hB0 hXB A
  have hE2 : ∫ ω, 1 / (Fintype.card U : ℝ) * (∑ i, (Z i ω - ν)) ^ 2 ∂P
      = 1 / (Fintype.card U : ℝ) * ∑ i, ∑ j, 1 * m i j := by
    rw [integral_const_mul]
    congr 1
    have hsq : ∀ ω, (∑ i, (Z i ω - ν)) ^ 2 = quadForm (fun _ _ => 1) X ω := fun ω => by
      simp only [quadForm, one_mul, sq, Finset.sum_mul_sum, X]
    simp only [hsq]
    exact integral_quadForm P X hX B hB0 hXB _
  -- single-unit covariance bound
  have hcov : ∀ i k, |m i k| ≤ 4 * α (dist (pos i) (pos k)) * (B * B) := by
    intro i k
    have hdiag : ∀ j, Measurable fun ω => (Z j ω, Z j ω) := fun j => (hZ j).prodMk (hZ j)
    have hφ : Measurable fun q : ℝ × ℝ => q.1 - ν := measurable_fst.sub_const ν
    have hmix2 : ∀ S T : Set (ℝ × ℝ), MeasurableSet S → MeasurableSet T →
        |P.real ((fun ω => (Z i ω, Z i ω)) ⁻¹' S ∩ (fun ω => (Z k ω, Z k ω)) ⁻¹' T)
          - P.real ((fun ω => (Z i ω, Z i ω)) ⁻¹' S) * P.real ((fun ω => (Z k ω, Z k ω)) ⁻¹' T)|
        ≤ α (dist (pos i) (pos k)) := by
      intro S T hS hT
      have hd : Measurable fun x : ℝ => (x, x) := measurable_id.prodMk measurable_id
      exact hmix i k _ _ (hd hS) (hd hT)
    have h := abs_cov_comp_le_of_mixing P (hdiag i) (hdiag k) hφ hφ B B
      (α (dist (pos i) (pos k))) (fun ω => hB i ω) (fun ω => hB k ω) hmix2
    simp only at h
    rw [hmean i, zero_mul, sub_zero] at h
    exact h
  -- per-term bound
  have hterm : ∀ i j, |(A i j - 1) * m i j|
      ≤ if κ < dist (pos i) (pos j) then 4 * B ^ 2 * α (dist (pos i) (pos j)) else 0 := by
    intro i j
    split_ifs with h
    · rw [abs_mul]
      have h1 : |A i j - 1| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hA0 i j, hA1 i j]
      calc |A i j - 1| * |m i j| ≤ 1 * (4 * α (dist (pos i) (pos j)) * (B * B)) :=
            mul_le_mul h1 (hcov i j) (abs_nonneg _) zero_le_one
        _ = 4 * B ^ 2 * α (dist (pos i) (pos j)) := by ring
    · push Not at h
      rw [hcover i j h]; simp
  rw [hE1, hE2, ← mul_sub, ← Finset.sum_sub_distrib]
  rcases Nat.eq_zero_or_pos (Fintype.card U) with hN | hN
  · rw [hN]; simp; positivity
  have hNr : (0 : ℝ) < Fintype.card U := by exact_mod_cast hN
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (Fintype.card U : ℝ))]
  have hrow : ∀ i, |∑ j, A i j * m i j - ∑ j, 1 * m i j| ≤ 4 * B ^ 2 * (c * T) := by
    intro i
    rw [← Finset.sum_sub_distrib]
    calc |∑ j, (A i j * m i j - 1 * m i j)| ≤ ∑ j, |(A i j - 1) * m i j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => by
            ring_nf))
      _ ≤ ∑ j, (if κ < dist (pos i) (pos j) then 4 * B ^ 2 * α (dist (pos i) (pos j)) else 0) :=
          Finset.sum_le_sum fun j _ => hterm i j
      _ = 4 * B ^ 2 * ∑ j ∈ univ.filter (fun j => κ < dist (pos i) (pos j)),
            α (dist (pos i) (pos j)) := by
          rw [← Finset.sum_filter, Finset.mul_sum]
      _ ≤ 4 * B ^ 2 * (c * T) := mul_le_mul_of_nonneg_left
          (decay_tail_sum_le hρ pos hsep α hα0 hanti κ T hT i) (by positivity)
  calc 1 / (Fintype.card U : ℝ) * |∑ i, (∑ j, A i j * m i j - ∑ j, 1 * m i j)|
      ≤ 1 / (Fintype.card U : ℝ) * ∑ _i : U, 4 * B ^ 2 * (c * T) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => hrow i)) (by positivity)
    _ = 4 * B ^ 2 * (c * T) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp

end Fixed

/-! ### Theorem SA(a), limit form -/

section Limit

/-- **Theorem SA(a) under α-mixing (repaired): `E σ̃̂² → σ̃²`.** For each `n`, let
[random potential outcomes](hyp:μ) be [measurable](hyp:hμ) and [bounded by `Y`](hyp:hY), with
[at most four watched clusters per unit](hyp:hΓ4). Suppose the conditional means `Z̃ᵢ`
[share a mean `νₙ`](hyp:hν) (SA.2(a)), sit on [`ρ₀`-separated units](hyp:hsep), and are
[α-mixing between single units](hyp:hmix) with [`α̃ ≥ 0` nonincreasing](hyp:hα0,hanti) and
[`∑ₛ (s+1) α̃(s) < ∞`](hyp:hS) (implied by SA.1). If [the kernel is `1` within `κₙ`](hyp:hcover)
(the lower sandwich of eq. (A.1); `depA_gridΓ_of_dist_le` on the grid with `κₙ = rₙ/2`),
[`κₙ → ∞`](hyp:hκ), and [`Var(n^{-1/2} ∑ Z̃ᵢ) → σ̃²`](hyp:hσ) (SA.2(b)), then
`E σ̃̂² → σ̃²`.

Compared with the paper: `mₙ → ∞` is replaced by `κₙ → ∞` (on the grid, `mₙ = o(n)`), which is
necessary (`hac_unbiased_fails_of_fixed_kappa`); mixing is needed only between single units. -/
theorem tendsto_integral_hac_of_mixing {U C : ℕ → Type*} [∀ n, Fintype (U n)]
    [∀ n, Fintype (C n)] [∀ n, DecidableEq (C n)]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (clus : ∀ n, U n → C n) (Γ : ∀ n, U n → Finset (C n))
    (μ : ∀ n, Ω n → U n → (U n → Bool) → ℝ) (hμ : ∀ n i d, Measurable fun ω => μ n ω i d)
    (hΓ4 : ∀ n i, (Γ n i).card ≤ 4)
    (Y : ℝ) (hY0 : 0 ≤ Y) (hY : ∀ n ω k d, |μ n ω k d| ≤ Y)
    (ν : ℕ → ℝ) (hν : ∀ n i, ∫ ω, condMean p hp0 hp1 (clus n) (Γ n) (μ n) i ω ∂(P n) = ν n)
    (ρ₀ : ℝ) (hρ : 0 < ρ₀) (pos : ∀ n, U n → ℝ × ℝ)
    (hsep : ∀ n i j, i ≠ j → ρ₀ ≤ dist (pos n i) (pos n j))
    (α : ℝ → ℝ) (hα0 : ∀ s, 0 ≤ α s) (hanti : Antitone α) (Sα : ℝ)
    (hS : ∀ N : ℕ, ∑ s ∈ Finset.range N, ((s : ℝ) + 1) * α s ≤ Sα)
    (hmix : ∀ n i k (S T : Set ℝ), MeasurableSet S → MeasurableSet T →
      |(P n).real (condMean p hp0 hp1 (clus n) (Γ n) (μ n) i ⁻¹' S
          ∩ condMean p hp0 hp1 (clus n) (Γ n) (μ n) k ⁻¹' T)
        - (P n).real (condMean p hp0 hp1 (clus n) (Γ n) (μ n) i ⁻¹' S)
          * (P n).real (condMean p hp0 hp1 (clus n) (Γ n) (μ n) k ⁻¹' T)|
        ≤ α (dist (pos n i) (pos n k)))
    (κ : ℕ → ℝ) (hκ : Tendsto κ atTop atTop)
    (hcover : ∀ n i j, dist (pos n i) (pos n j) ≤ κ n → depA (Γ n) i j = 1)
    (σ2 : ℝ)
    (hσ : Tendsto (fun n => ∫ ω, 1 / (Fintype.card (U n) : ℝ) *
        (∑ i, (condMean p hp0 hp1 (clus n) (Γ n) (μ n) i ω - ν n)) ^ 2 ∂(P n)) atTop (𝓝 σ2)) :
    Tendsto (fun n => ∫ ω, 1 / (Fintype.card (U n) : ℝ) * ∑ i, ∑ j, depA (Γ n) i j *
        ((condMean p hp0 hp1 (clus n) (Γ n) (μ n) i ω - ν n)
          * (condMean p hp0 hp1 (clus n) (Γ n) (μ n) j ω - ν n)) ∂(P n)) atTop (𝓝 σ2) := by
  set f : ℕ → ℝ := fun s => ((s : ℝ) + 1) * α s
  have hf0 : ∀ s, 0 ≤ f s := fun s => mul_nonneg (by positivity) (hα0 _)
  have hf : Summable f := summable_of_sum_range_le hf0 hS
  set tail : ℕ → ℝ := fun K => ∑' s, f (s + K)
  have htail : Tendsto tail atTop (𝓝 0) := tendsto_sum_nat_add f
  have hK : Tendsto (fun n => ⌊κ n⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp hκ
  set B := 2 * ((1 / p ^ 4 + 1 / (1 - p) ^ 4) * Y)
  set c := 4 * (1 / ρ₀ + 1) * (2 / ρ₀ + 1)
  have hW0 : 0 ≤ 1 / p ^ 4 + 1 / (1 - p) ^ 4 := by
    have : (0 : ℝ) < p ^ 4 := pow_pos hp0 _
    have : (0 : ℝ) < (1 - p) ^ 4 := pow_pos (by linarith) _
    positivity
  have hB0 : 0 ≤ B := by positivity
  set a : ℕ → ℝ := fun n => ∫ ω, 1 / (Fintype.card (U n) : ℝ) * ∑ i, ∑ j, depA (Γ n) i j *
        ((condMean p hp0 hp1 (clus n) (Γ n) (μ n) i ω - ν n)
          * (condMean p hp0 hp1 (clus n) (Γ n) (μ n) j ω - ν n)) ∂(P n)
  set v : ℕ → ℝ := fun n => ∫ ω, 1 / (Fintype.card (U n) : ℝ) *
        (∑ i, (condMean p hp0 hp1 (clus n) (Γ n) (μ n) i ω - ν n)) ^ 2 ∂(P n)
  have hgap : ∀ n, |a n - v n| ≤ 4 * B ^ 2 * (c * tail ⌊κ n⌋₊) := by
    intro n
    rcases Nat.eq_zero_or_pos (Fintype.card (U n)) with hN | hN
    · have : IsEmpty (U n) := Fintype.card_eq_zero_iff.mp hN
      simp only [a, v, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, integral_zero, sub_self,
        abs_zero, zero_pow two_ne_zero]
      have : 0 ≤ tail ⌊κ n⌋₊ := tsum_nonneg fun s => hf0 _
      positivity
    obtain ⟨hXm, hXB, hmean⟩ := condMean_centered (P n) p hp0 hp1 (clus n) (Γ n) (μ n) (hμ n) Y
      (hY n) (hΓ4 n) hN (ν n) (hν n)
    exact abs_sigmaTilde_sub_le (P n) (condMean p hp0 hp1 (clus n) (Γ n) (μ n))
      (fun i => measurable_condMean p hp0 hp1 (clus n) (Γ n) (μ n) (hμ n) i) (ν n) B hB0 hXB
      hmean hρ (pos n) (hsep n) α hα0 hanti (hmix n) (depA (Γ n)) (depA_nonneg (Γ n))
      (depA_le_one (Γ n)) (κ n) (hcover n) (tail ⌊κ n⌋₊)
      (fun N => sum_Ico_le_tsum_shift f hf0 hf _ N)
  have hdiff : Tendsto (fun n => a n - v n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => (Real.norm_eq_abs _).trans_le (hgap n)) ?_
    simpa using ((htail.comp hK).const_mul c).const_mul (4 * B ^ 2)
  have := hσ.add hdiff
  simp only [add_zero] at this
  refine this.congr fun n => ?_
  simp only [v, a]
  ring

end Limit

/-! ### Theorem SA(b) under α-mixing -/

section VarMixing

variable {U C : Type*} [Fintype U] [Fintype C] [DecidableEq C]
  {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (clus : U → C) (Γ : U → Finset C)
  (μ : Ω → U → (U → Bool) → ℝ)

/-- **Theorem SA(b) under α-mixing, finite sample, abstract dependence weight.** Let
[the potential outcomes be drawn at random](hyp:μ), [measurably](hyp:hμ) and
[bounded by `Y`](hyp:hY), with [at most four watched clusters per unit](hyp:hΓ4) and
[rows of `A` summing to at most `c n/m`](hyp:hdeg). Suppose [the conditional means share a
common mean `ν`](hyp:hν) (Assumption SA.2(a)), [events of `(Z̃ᵢ, Z̃ⱼ)` and `(Z̃ₖ, Z̃ₗ)` are
`aᵢⱼₖₗ`-close to independent](hyp:hmix), and [`aᵢⱼₖₗ ≤ gᵢₖ + gᵢₗ + gⱼₖ + gⱼₗ`](hyp:ha) for
[a nonnegative weight `g`](hyp:hg0) with [row sums at most `Λ`](hyp:hg). Then the
`ν`-centered HAC statistic `σ̃̂² = (1/n) ∑ᵢ∑ⱼ Aᵢⱼ (Z̃ᵢ − ν)(Z̃ⱼ − ν)` has
`Var σ̃̂² ≤ 16 (2W₄Y)⁴ c² Λ n/m²`. -/
theorem var_hac_le_of_mixing (hμ : ∀ i d, Measurable fun ω => μ ω i d)
    (Y : ℝ) (hY0 : 0 ≤ Y) (hY : ∀ ω k d, |μ ω k d| ≤ Y) (hΓ4 : ∀ i, (Γ i).card ≤ 4)
    (M : ℝ) (hM : 0 < M) (hN : 0 < Fintype.card U)
    (c : ℝ) (hc : 0 ≤ c) (hdeg : ∀ i, ∑ j, depA Γ i j ≤ c * (Fintype.card U : ℝ) / M)
    (ν : ℝ) (hν : ∀ i, ∫ ω, condMean p hp0 hp1 clus Γ μ i ω ∂P = ν)
    (a : U → U → U → U → ℝ)
    (hmix : ∀ i j k l (S T : Set (ℝ × ℝ)), MeasurableSet S → MeasurableSet T →
      |P.real ((fun ω => (condMean p hp0 hp1 clus Γ μ i ω, condMean p hp0 hp1 clus Γ μ j ω)) ⁻¹' S
          ∩ (fun ω => (condMean p hp0 hp1 clus Γ μ k ω, condMean p hp0 hp1 clus Γ μ l ω)) ⁻¹' T)
        - P.real ((fun ω => (condMean p hp0 hp1 clus Γ μ i ω,
            condMean p hp0 hp1 clus Γ μ j ω)) ⁻¹' S)
          * P.real ((fun ω => (condMean p hp0 hp1 clus Γ μ k ω,
            condMean p hp0 hp1 clus Γ μ l ω)) ⁻¹' T)| ≤ a i j k l)
    (g : U → U → ℝ) (hg0 : ∀ i j, 0 ≤ g i j) (Λ : ℝ) (hg : ∀ i, ∑ k, g i k ≤ Λ)
    (ha : ∀ i j k l, a i j k l ≤ g i k + g i l + g j k + g j l) :
    let S := fun ω => 1 / (Fintype.card U : ℝ) * ∑ i, ∑ j, depA Γ i j *
        ((condMean p hp0 hp1 clus Γ μ i ω - ν) * (condMean p hp0 hp1 clus Γ μ j ω - ν))
    ∫ ω, (S ω - ∫ ω', S ω' ∂P) ^ 2 ∂P
      ≤ 16 * (2 * ((1 / p ^ 4 + 1 / (1 - p) ^ 4) * Y)) ^ 4 * c ^ 2 * Λ
          * (Fintype.card U : ℝ) / M ^ 2 := by
  intro S
  set N : ℝ := (Fintype.card U : ℝ)
  have hN0 : (0 : ℝ) < N := by simp only [N]; exact_mod_cast hN
  obtain ⟨hXm, hB, hmean⟩ := condMean_centered P p hp0 hp1 clus Γ μ hμ Y hY hΓ4 hN ν hν
  have hW0 : 0 ≤ 1 / p ^ 4 + 1 / (1 - p) ^ 4 := by
    have : (0 : ℝ) < p ^ 4 := pow_pos hp0 _
    have : (0 : ℝ) < (1 - p) ^ 4 := pow_pos (by linarith) _
    positivity
  set B := 2 * ((1 / p ^ 4 + 1 / (1 - p) ^ 4) * Y)
  have hB0 : 0 ≤ B := by positivity
  set Z := condMean p hp0 hp1 clus Γ μ
  have hZm : ∀ i, Measurable (Z i) := measurable_condMean p hp0 hp1 clus Γ μ hμ
  set X : U → Ω → ℝ := fun i ω => Z i ω - ν
  set u : U → U → ℝ := fun i j => depA Γ i j / N
  have hS : S = quadForm u X := by
    funext ω
    simp only [S, quadForm, u, X, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hu0 : ∀ i j, 0 ≤ u i j := fun i j => div_nonneg (depA_nonneg Γ i j) hN0.le
  have hrow : ∀ i, ∑ j, u i j ≤ c / M := fun i => by
    simp only [u, ← Finset.sum_div]
    rw [div_le_iff₀ hN0]
    calc _ ≤ c * N / M := hdeg i
      _ = c / M * N := by ring
  have hcol : ∀ j, ∑ i, u i j ≤ c / M := fun j => by
    simpa only [u, depA_symm Γ _ j] using hrow j
  -- fourth-order covariances from Ibragimov's inequality for the pairs
  have h4 : ∀ i j k l, |∫ ω, X i ω * X j ω * (X k ω * X l ω) ∂P
      - (∫ ω, X i ω * X j ω ∂P) * ∫ ω, X k ω * X l ω ∂P| ≤ 4 * a i j k l * (B ^ 2 * B ^ 2) := by
    intro i j k l
    have hb : ∀ x y ω, |(Z x ω - ν) * (Z y ω - ν)| ≤ B ^ 2 := fun x y ω => by
      rw [abs_mul, sq]; exact mul_le_mul (hB x ω) (hB y ω) (abs_nonneg _) hB0
    have hm : Measurable fun q : ℝ × ℝ => (q.1 - ν) * (q.2 - ν) :=
      (measurable_fst.sub_const ν).mul (measurable_snd.sub_const ν)
    exact abs_cov_comp_le_of_mixing P ((hZm i).prodMk (hZm j)) ((hZm k).prodMk (hZm l)) hm hm
      (B ^ 2) (B ^ 2) (a i j k l) (hb i j) (hb k l) (hmix i j k l)
  have hV := var_quadForm_le P X hXm B hB0 hB u _ h4
  have hcount := sum_quad_decay_le u hu0 (c / M) (by positivity) hrow hcol g hg0 Λ hg
  rw [hS]
  refine hV.trans ?_
  calc _ ≤ 4 * B ^ 4 * ∑ i, ∑ j, ∑ k, ∑ l, u i j * u k l * (g i k + g i l + g j k + g j l) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
        rw [abs_of_nonneg (hu0 i j), abs_of_nonneg (hu0 k l)]
        have h2 : u i j * u k l * a i j k l ≤ u i j * u k l * (g i k + g i l + g j k + g j l) :=
          mul_le_mul_of_nonneg_left (ha i j k l) (mul_nonneg (hu0 i j) (hu0 k l))
        have e : u i j * u k l * (4 * a i j k l * (B ^ 2 * B ^ 2))
            = 4 * B ^ 4 * (u i j * u k l * a i j k l) := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ 4 * B ^ 4 * (4 * N * (c / M) ^ 2 * Λ) :=
        mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = _ := by field_simp; ring

/-- **Theorem SA(b) under α-mixing, finite sample.** As `var_hac_le_of_mixing`, for
[`ρ₀`-separated units in the plane](hyp:hsep) whose conditional means are
[α-mixing over pairs](hyp:hmix): for events `S, T` of `(Z̃ᵢ, Z̃ⱼ)` and `(Z̃ₖ, Z̃ₗ)`,
`|P(S ∩ T) − P(S)P(T)| ≤ α̃(ρ({i,j},{k,l}))`, with `ρ` the minimum cross distance, for
[`α̃ ≥ 0` nonincreasing](hyp:hα0,hanti) with [`∑ₛ (s+1) α̃(s) ≤ S_α`](hyp:hS) (implied by
Assumption SA.1). Then `Var σ̃̂² ≤ 16 (2W₄Y)⁴ c² · 4(1/ρ₀ + 1)(2/ρ₀ + 1) S_α · n/m²`, with a
constant that does not depend on `n`. -/
theorem var_hac_le_of_separated_mixing (hμ : ∀ i d, Measurable fun ω => μ ω i d)
    (Y : ℝ) (hY0 : 0 ≤ Y) (hY : ∀ ω k d, |μ ω k d| ≤ Y) (hΓ4 : ∀ i, (Γ i).card ≤ 4)
    (M : ℝ) (hM : 0 < M) (hN : 0 < Fintype.card U)
    (c : ℝ) (hc : 0 ≤ c) (hdeg : ∀ i, ∑ j, depA Γ i j ≤ c * (Fintype.card U : ℝ) / M)
    (ν : ℝ) (hν : ∀ i, ∫ ω, condMean p hp0 hp1 clus Γ μ i ω ∂P = ν)
    (ρ₀ : ℝ) (hρ : 0 < ρ₀) (pos : U → ℝ × ℝ)
    (hsep : ∀ i j, i ≠ j → ρ₀ ≤ dist (pos i) (pos j))
    (α : ℝ → ℝ) (hα0 : ∀ s, 0 ≤ α s) (hanti : Antitone α) (Sα : ℝ)
    (hS : ∀ N : ℕ, ∑ s ∈ Finset.range N, ((s : ℝ) + 1) * α s ≤ Sα)
    (hmix : ∀ i j k l (S T : Set (ℝ × ℝ)), MeasurableSet S → MeasurableSet T →
      |P.real ((fun ω => (condMean p hp0 hp1 clus Γ μ i ω, condMean p hp0 hp1 clus Γ μ j ω)) ⁻¹' S
          ∩ (fun ω => (condMean p hp0 hp1 clus Γ μ k ω, condMean p hp0 hp1 clus Γ μ l ω)) ⁻¹' T)
        - P.real ((fun ω => (condMean p hp0 hp1 clus Γ μ i ω,
            condMean p hp0 hp1 clus Γ μ j ω)) ⁻¹' S)
          * P.real ((fun ω => (condMean p hp0 hp1 clus Γ μ k ω,
            condMean p hp0 hp1 clus Γ μ l ω)) ⁻¹' T)|
        ≤ α (min (min (dist (pos i) (pos k)) (dist (pos i) (pos l)))
              (min (dist (pos j) (pos k)) (dist (pos j) (pos l))))) :
    let S := fun ω => 1 / (Fintype.card U : ℝ) * ∑ i, ∑ j, depA Γ i j *
        ((condMean p hp0 hp1 clus Γ μ i ω - ν) * (condMean p hp0 hp1 clus Γ μ j ω - ν))
    ∫ ω, (S ω - ∫ ω', S ω' ∂P) ^ 2 ∂P
      ≤ 16 * (2 * ((1 / p ^ 4 + 1 / (1 - p) ^ 4) * Y)) ^ 4 * c ^ 2
          * (4 * (1 / ρ₀ + 1) * (2 / ρ₀ + 1) * Sα) * (Fintype.card U : ℝ) / M ^ 2 :=
  var_hac_le_of_mixing P p hp0 hp1 clus Γ μ hμ Y hY0 hY hΓ4 M hM hN c hc hdeg ν hν _ hmix
    (fun i k => α (dist (pos i) (pos k))) (fun _ _ => hα0 _) _
    (fun i => decay_sum_le hρ pos hsep α hα0 hanti Sα hS i)
    (fun _ _ _ _ => min4_le_sum hα0 _ _ _ _)

end VarMixing

section VarMixingLimit

/-- **Theorem SA(b) under α-mixing: `Var σ̃̂² = O(n/mₙ²)`.** For each `n`, let
[`n` units](hyp:hcard) carry [random potential outcomes](hyp:μ), [measurable](hyp:hμ) and
[bounded by `Y`](hyp:hY), with [at most four watched clusters per unit](hyp:hΓ4) and
[rows of `A` summing to at most `c n/mₙ`](hyp:hdeg). Suppose the conditional means
[share a mean `νₙ`](hyp:hν) (SA.2(a)), sit on [`ρ₀`-separated units](hyp:hsep), and are
[α-mixing over pairs](hyp:hmix) with coefficient at most `α̃` of the minimum cross distance,
[`α̃ ≥ 0` nonincreasing](hyp:hα0,hanti) and [`∑ₛ (s+1) α̃(s) < ∞`](hyp:hS) (implied by SA.1).
Then the `ν`-centered HAC statistic has `Var σ̃̂² = O(n/mₙ²)`. Neither `mₙ → ∞` nor SA.2(b)
is needed. -/
theorem isBigO_var_hac_of_mixing {U C : ℕ → Type*} [∀ n, Fintype (U n)]
    [∀ n, Fintype (C n)] [∀ n, DecidableEq (C n)]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (clus : ∀ n, U n → C n) (Γ : ∀ n, U n → Finset (C n))
    (μ : ∀ n, Ω n → U n → (U n → Bool) → ℝ) (hμ : ∀ n i d, Measurable fun ω => μ n ω i d)
    (hcard : ∀ n, Fintype.card (U n) = n) (hΓ4 : ∀ n i, (Γ n i).card ≤ 4)
    (Y : ℝ) (hY0 : 0 ≤ Y) (hY : ∀ n ω k d, |μ n ω k d| ≤ Y)
    (M : ℕ → ℝ) (hMpos : ∀ n, 0 < M n)
    (c : ℝ) (hc : 0 ≤ c) (hdeg : ∀ n i, ∑ j, depA (Γ n) i j ≤ c * n / M n)
    (ν : ℕ → ℝ) (hν : ∀ n i, ∫ ω, condMean p hp0 hp1 (clus n) (Γ n) (μ n) i ω ∂(P n) = ν n)
    (ρ₀ : ℝ) (hρ : 0 < ρ₀) (pos : ∀ n, U n → ℝ × ℝ)
    (hsep : ∀ n i j, i ≠ j → ρ₀ ≤ dist (pos n i) (pos n j))
    (α : ℝ → ℝ) (hα0 : ∀ s, 0 ≤ α s) (hanti : Antitone α) (Sα : ℝ)
    (hS : ∀ N : ℕ, ∑ s ∈ Finset.range N, ((s : ℝ) + 1) * α s ≤ Sα)
    (hmix : ∀ n i j k l (S T : Set (ℝ × ℝ)), MeasurableSet S → MeasurableSet T →
      |(P n).real ((fun ω => (condMean p hp0 hp1 (clus n) (Γ n) (μ n) i ω,
            condMean p hp0 hp1 (clus n) (Γ n) (μ n) j ω)) ⁻¹' S
          ∩ (fun ω => (condMean p hp0 hp1 (clus n) (Γ n) (μ n) k ω,
            condMean p hp0 hp1 (clus n) (Γ n) (μ n) l ω)) ⁻¹' T)
        - (P n).real ((fun ω => (condMean p hp0 hp1 (clus n) (Γ n) (μ n) i ω,
            condMean p hp0 hp1 (clus n) (Γ n) (μ n) j ω)) ⁻¹' S)
          * (P n).real ((fun ω => (condMean p hp0 hp1 (clus n) (Γ n) (μ n) k ω,
            condMean p hp0 hp1 (clus n) (Γ n) (μ n) l ω)) ⁻¹' T)|
        ≤ α (min (min (dist (pos n i) (pos n k)) (dist (pos n i) (pos n l)))
              (min (dist (pos n j) (pos n k)) (dist (pos n j) (pos n l))))) :
    (fun n => ∫ ω, ((1 / (Fintype.card (U n) : ℝ) * ∑ i, ∑ j, depA (Γ n) i j *
        ((condMean p hp0 hp1 (clus n) (Γ n) (μ n) i ω - ν n)
          * (condMean p hp0 hp1 (clus n) (Γ n) (μ n) j ω - ν n)))
        - ∫ ω', 1 / (Fintype.card (U n) : ℝ) * ∑ i, ∑ j, depA (Γ n) i j *
        ((condMean p hp0 hp1 (clus n) (Γ n) (μ n) i ω' - ν n)
          * (condMean p hp0 hp1 (clus n) (Γ n) (μ n) j ω' - ν n)) ∂(P n)) ^ 2 ∂(P n))
      =O[atTop] (fun n => (n : ℝ) / M n ^ 2) := by
  set K := 16 * (2 * ((1 / p ^ 4 + 1 / (1 - p) ^ 4) * Y)) ^ 4 * c ^ 2
    * (4 * (1 / ρ₀ + 1) * (2 / ρ₀ + 1) * Sα)
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hN : 0 < Fintype.card (U n) := by rw [hcard n]; omega
  have h := var_hac_le_of_separated_mixing (P n) p hp0 hp1 (clus n) (Γ n) (μ n) (hμ n) Y hY0
    (hY n) (hΓ4 n) (M n) (hMpos n) hN c hc (by simpa only [hcard n] using hdeg n) (ν n) (hν n)
    ρ₀ hρ (pos n) (hsep n) α hα0 hanti Sα hS (hmix n)
  have e : (Fintype.card (U n) : ℝ) = n := by rw [hcard n]
  have hM2 : 0 < M n ^ 2 := pow_pos (hMpos n) 2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun ω => sq_nonneg _),
    abs_of_nonneg (by positivity)]
  refine h.trans (le_of_eq ?_)
  rw [e]
  ring

/-- **Theorem SA(b) under α-mixing, at the paper's rate: `Var σ̃̂² = O(n²/mₙ³)`.** As
`isBigO_var_hac_of_mixing`, with [`mₙ ≤ n` for `n ≥ 1`](hyp:hmn) (Assumption 4), under which
`n/mₙ² ≤ n²/mₙ³`. -/
theorem isBigO_var_hac_paperRate_of_mixing {U C : ℕ → Type*} [∀ n, Fintype (U n)]
    [∀ n, Fintype (C n)] [∀ n, DecidableEq (C n)]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (clus : ∀ n, U n → C n) (Γ : ∀ n, U n → Finset (C n))
    (μ : ∀ n, Ω n → U n → (U n → Bool) → ℝ) (hμ : ∀ n i d, Measurable fun ω => μ n ω i d)
    (hcard : ∀ n, Fintype.card (U n) = n) (hΓ4 : ∀ n i, (Γ n i).card ≤ 4)
    (Y : ℝ) (hY0 : 0 ≤ Y) (hY : ∀ n ω k d, |μ n ω k d| ≤ Y)
    (M : ℕ → ℝ) (hMpos : ∀ n, 0 < M n) (hmn : ∀ n, 1 ≤ n → M n ≤ n)
    (c : ℝ) (hc : 0 ≤ c) (hdeg : ∀ n i, ∑ j, depA (Γ n) i j ≤ c * n / M n)
    (ν : ℕ → ℝ) (hν : ∀ n i, ∫ ω, condMean p hp0 hp1 (clus n) (Γ n) (μ n) i ω ∂(P n) = ν n)
    (ρ₀ : ℝ) (hρ : 0 < ρ₀) (pos : ∀ n, U n → ℝ × ℝ)
    (hsep : ∀ n i j, i ≠ j → ρ₀ ≤ dist (pos n i) (pos n j))
    (α : ℝ → ℝ) (hα0 : ∀ s, 0 ≤ α s) (hanti : Antitone α) (Sα : ℝ)
    (hS : ∀ N : ℕ, ∑ s ∈ Finset.range N, ((s : ℝ) + 1) * α s ≤ Sα)
    (hmix : ∀ n i j k l (S T : Set (ℝ × ℝ)), MeasurableSet S → MeasurableSet T →
      |(P n).real ((fun ω => (condMean p hp0 hp1 (clus n) (Γ n) (μ n) i ω,
            condMean p hp0 hp1 (clus n) (Γ n) (μ n) j ω)) ⁻¹' S
          ∩ (fun ω => (condMean p hp0 hp1 (clus n) (Γ n) (μ n) k ω,
            condMean p hp0 hp1 (clus n) (Γ n) (μ n) l ω)) ⁻¹' T)
        - (P n).real ((fun ω => (condMean p hp0 hp1 (clus n) (Γ n) (μ n) i ω,
            condMean p hp0 hp1 (clus n) (Γ n) (μ n) j ω)) ⁻¹' S)
          * (P n).real ((fun ω => (condMean p hp0 hp1 (clus n) (Γ n) (μ n) k ω,
            condMean p hp0 hp1 (clus n) (Γ n) (μ n) l ω)) ⁻¹' T)|
        ≤ α (min (min (dist (pos n i) (pos n k)) (dist (pos n i) (pos n l)))
              (min (dist (pos n j) (pos n k)) (dist (pos n j) (pos n l))))) :
    (fun n => ∫ ω, ((1 / (Fintype.card (U n) : ℝ) * ∑ i, ∑ j, depA (Γ n) i j *
        ((condMean p hp0 hp1 (clus n) (Γ n) (μ n) i ω - ν n)
          * (condMean p hp0 hp1 (clus n) (Γ n) (μ n) j ω - ν n)))
        - ∫ ω', 1 / (Fintype.card (U n) : ℝ) * ∑ i, ∑ j, depA (Γ n) i j *
        ((condMean p hp0 hp1 (clus n) (Γ n) (μ n) i ω' - ν n)
          * (condMean p hp0 hp1 (clus n) (Γ n) (μ n) j ω' - ν n)) ∂(P n)) ^ 2 ∂(P n))
      =O[atTop] (fun n => (n : ℝ) ^ 2 / M n ^ 3) := by
  refine (isBigO_var_hac_of_mixing P p hp0 hp1 clus Γ μ hμ hcard hΓ4 Y hY0 hY M hMpos c hc hdeg
    ν hν ρ₀ hρ pos hsep α hα0 hanti Sα hS hmix).trans ?_
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hM := hMpos n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left (hmn n hn1) (by positivity : (0 : ℝ) ≤ n * M n ^ 2)
  nlinarith

end VarMixingLimit

end ExperimentLib.Leung

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.Leung

@[deprecated (since := "2026-12-13")]
alias leung_theoremSA_a_mixing := tendsto_integral_hac_of_mixing

end ExperimentLib.Leung
