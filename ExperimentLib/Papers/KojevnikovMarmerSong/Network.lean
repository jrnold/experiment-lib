/-
Kojevnikov, Marmer & Song (2021), arXiv:1903.01059v6, Section 3.2 and Appendix A.2: the network
statistics `δ^∂_n(s; k)`, `Δ_n(s, m; k)`, `c_n(s, m; k)` and the counting bounds that turn the
triple and quadruple sums of the CLT bound into sums over shells.
-/
module

public import ExperimentLib.Papers.KojevnikovMarmerSong.BerryEsseen
import Mathlib.Analysis.MeanInequalities

/-!
# Network statistics and the shell counts

For a symmetric distance `d` on a finite node set `N` (`n = |N|`):

* `shell d s i = N^∂(i; s) = {k : d i k = s}`;
* `outer d m s i k = |N(i; m) \ N(k; s − 1)| = #{j : d i j ≤ m, d k j ≥ s}`;
* `deltaShell d s q = δ^∂(s; q) = n⁻¹ ∑ᵢ |N^∂(i; s)|^q` (KMS eq. (3.1));
* `bigDelta d s m q = Δ(s, m; q) = n⁻¹ ∑ᵢ max_{k ∈ N^∂(i;s)} |N(i;m) \ N(k;s−1)|^q` (eq. (3.2));
* `cn d s m k = c_n(s, m; k) = inf_{α>1} Δ(s,m;kα)^{1/α} δ^∂(s; α/(α−1))^{1−1/α}` (eq. (3.3)).

The two counting bounds proved here are

* `sumTriple_le`: `S₃ ≤ 2 ∑_s ρ₃(s) ∑ᵢ ∑_{k ∈ N^∂(i;s)} |N(i;m) \ N(k;s−1)|`;
* `sumQuad_le`: `S₄ ≤ 4 ∑_s ρ₄(s) ∑ᵢ ∑_{k ∈ N^∂(i;s)} |N(i;m) \ N(k;s−1)|²`,

and `shellCount_le_cn` is the Hölder step `∑ᵢ ∑_{k ∈ N^∂(i;s)} |…|^q ≤ n c_n(s, m; q)`.
The paper's display for the triple sum in the proof of Lemma A.2 has no factor `2`: it counts only
the triples whose distance `d(k, {i, j})` is attained at `i`. The lemma here is an upper bound and
does not show that the factor is needed; `tests/test_exact_kojevnikov_marmer_song.py` does, on a
3-node path.
-/

@[expose] public section
noncomputable section

open Finset Real

namespace ExperimentLib
namespace KMS

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The shell `N^∂(i; s) = {k : d i k = s}`. -/
def shell (d : ι → ι → ℕ) (s : ℕ) (i : ι) : Finset ι := univ.filter fun k ↦ d i k = s

/-- `|N(i; m) \ N(k; s − 1)|`, the nodes within `m` of `i` and at least `s` from `k`. -/
def outer (d : ι → ι → ℕ) (m s : ℕ) (i k : ι) : ℕ := ((ball d m i).filter fun j ↦ s ≤ d k j).card

/-- `δ^∂_n(s; q)`, the `q`-th moment of the shell sizes. -/
def deltaShell (d : ι → ι → ℕ) (s : ℕ) (q : ℝ) : ℝ :=
  (∑ i, ((shell d s i).card : ℝ) ^ q) / Fintype.card ι

/-- `Δ_n(s, m; q)`. -/
def bigDelta (d : ι → ι → ℕ) (s m : ℕ) (q : ℝ) : ℝ :=
  (∑ i, (((shell d s i).sup fun k ↦ outer d m s i k : ℕ) : ℝ) ^ q) / Fintype.card ι

/-- `c_n(s, m; k)`. -/
def cn (d : ι → ι → ℕ) (s m : ℕ) (k : ℝ) : ℝ :=
  ⨅ α : Set.Ioi (1 : ℝ),
    bigDelta d s m (k * α) ^ (1 / (α : ℝ)) * deltaShell d s (α / (α - 1)) ^ (1 - 1 / (α : ℝ))

/-- `∑ᵢ ∑_{k ∈ N^∂(i;s)} |N(i;m) \ N(k;s−1)|^q`. -/
def shellCount (d : ι → ι → ℕ) (m s q : ℕ) : ℝ :=
  ∑ i, ∑ k ∈ shell d s i, (outer d m s i k : ℝ) ^ q

omit [DecidableEq ι] in
lemma shellCount_nonneg (d : ι → ι → ℕ) (m s q : ℕ) : 0 ≤ shellCount d m s q :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity

omit [DecidableEq ι] in
/-- The Hölder step: `∑ᵢ ∑_{k ∈ N^∂(i;s)} |N(i;m) \ N(k;s−1)|^q ≤ n c_n(s, m; q)`. -/
theorem shellCount_le_cn (d : ι → ι → ℕ) (m s q : ℕ) :
    shellCount d m s q ≤ Fintype.card ι * cn d s m q := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hn | hn
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn
    simp [shellCount]
  have hn' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  rw [← div_le_iff₀' hn']
  have : Nonempty (Set.Ioi (1 : ℝ)) := ⟨⟨2, by norm_num⟩⟩
  refine le_ciInf fun ⟨α, hα⟩ ↦ ?_
  simp only [Set.mem_Ioi] at hα
  set a : ι → ℝ := fun i ↦ (((shell d s i).sup fun k ↦ outer d m s i k : ℕ) : ℝ)
  set b : ι → ℝ := fun i ↦ ((shell d s i).card : ℝ)
  have ha : ∀ i, 0 ≤ a i := fun i ↦ Nat.cast_nonneg _
  have hb : ∀ i, 0 ≤ b i := fun i ↦ Nat.cast_nonneg _
  have h1 : shellCount d m s q ≤ ∑ i, a i ^ q * b i := by
    refine sum_le_sum fun i _ ↦ ?_
    calc ∑ k ∈ shell d s i, (outer d m s i k : ℝ) ^ q ≤ ∑ _k ∈ shell d s i, a i ^ q :=
          sum_le_sum fun k hk ↦ pow_le_pow_left₀ (Nat.cast_nonneg _)
            (Nat.cast_le.mpr (Finset.le_sup (f := fun k ↦ outer d m s i k) hk)) q
      _ = a i ^ q * b i := by rw [sum_const, nsmul_eq_mul, mul_comm]
  have hpq := Real.HolderConjugate.conjExponent hα
  have h2 := inner_le_Lp_mul_Lq_of_nonneg univ hpq (f := fun i ↦ a i ^ q) (g := b)
    (fun i _ ↦ pow_nonneg (ha i) q) (fun i _ ↦ hb i)
  have hconj : 1 / Real.conjExponent α = 1 - 1 / α := by
    unfold Real.conjExponent
    rw [one_div_div, sub_div, div_self (by linarith : α ≠ 0)]
  have hA : ∑ i, (a i ^ q) ^ α = Fintype.card ι * bigDelta d s m (q * α) := by
    unfold bigDelta; rw [mul_div_cancel₀ _ hn'.ne']
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← rpow_natCast, ← rpow_mul (ha i)]
  have hB : ∑ i, b i ^ Real.conjExponent α = Fintype.card ι * deltaShell d s (α / (α - 1)) := by
    unfold deltaShell; rw [mul_div_cancel₀ _ hn'.ne']; rfl
  have hΔ0 : 0 ≤ bigDelta d s m (q * α) :=
    div_nonneg (sum_nonneg fun i _ ↦ rpow_nonneg (ha i) _) (Nat.cast_nonneg _)
  have hδ0 : 0 ≤ deltaShell d s (α / (α - 1)) :=
    div_nonneg (sum_nonneg fun i _ ↦ rpow_nonneg (hb i) _) (Nat.cast_nonneg _)
  rw [hA, hB, hconj, mul_rpow hn'.le hΔ0, mul_rpow hn'.le hδ0] at h2
  have hnn : (Fintype.card ι : ℝ) ^ (1 / α) * (Fintype.card ι : ℝ) ^ (1 - 1 / α) =
      Fintype.card ι := by
    rw [← rpow_add hn']; norm_num
  rw [div_le_iff₀' hn']
  calc shellCount d m s q ≤ _ := h1.trans h2
    _ = ((Fintype.card ι : ℝ) ^ (1 / α) * (Fintype.card ι : ℝ) ^ (1 - 1 / α)) *
          (bigDelta d s m (q * α) ^ (1 / α) * deltaShell d s (α / (α - 1)) ^ (1 - 1 / α)) := by
        ring
    _ = _ := by rw [hnn]

omit [DecidableEq ι] in
/-- Regrouping a double sum by the value of the distance. -/
lemma sum_sum_eq_sum_shell (d : ι → ι → ℕ) {D : ℕ} (hD : ∀ i k, d i k ≤ D) (ρ : ℕ → ℝ)
    (F : ℕ → ι → ι → ℝ) :
    ∑ i, ∑ k, ρ (d i k) * F (d i k) i k =
      ∑ s ∈ range (D + 1), ρ s * ∑ i, ∑ k ∈ shell d s i, F s i k := by
  simp_rw [mul_sum]
  rw [Finset.sum_comm (s := range (D + 1))]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := range (D + 1)) (g := d i)
    (fun k _ ↦ mem_range.mpr (Nat.lt_succ_of_le (hD i k)))
    (fun k ↦ ρ (d i k) * F (d i k) i k)]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun k hk ↦ ?_
  rw [(mem_filter.mp hk).2]

omit [DecidableEq ι] in
/-- Counting the `j` coordinate: `∑ⱼ [d i j ≤ m ∧ d i k ≤ d j k] = |N(i;m) \ N(k; d i k − 1)|`. -/
lemma sum_ite_eq_outer (d : ι → ι → ℕ) (hsymm : ∀ i j, d i j = d j i) (m : ℕ) (i k : ι) (c : ℝ) :
    ∑ j, (if d i j ≤ m ∧ d i k ≤ d j k then c else 0) = (outer d m (d i k) i k : ℝ) * c := by
  rw [← Finset.sum_filter (p := fun j ↦ d i j ≤ m ∧ d i k ≤ d j k) (f := fun _ ↦ c),
    sum_const, nsmul_eq_mul]
  congr 2
  unfold outer ball
  rw [filter_filter]
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and, hsymm j k]

variable {C M p : ℝ} {θ : ℕ → ℝ}

lemma rho3_nonneg (hC : 0 ≤ C) (hM : 0 ≤ M) (hθ : ∀ s, 0 ≤ θ s) (s : ℕ) :
    0 ≤ rho3 C M p θ s := by
  unfold rho3; split_ifs
  · positivity
  · exact mul_nonneg (by positivity) (rpow_nonneg (le_min (hθ s) zero_le_one) _)

lemma rho4_nonneg (hC : 0 ≤ C) (hM : 0 ≤ M) (hθ : ∀ s, 0 ≤ θ s) (s : ℕ) :
    0 ≤ rho4 C M p θ s := by
  unfold rho4; split_ifs
  · positivity
  · exact mul_nonneg (by positivity) (rpow_nonneg (le_min (hθ s) zero_le_one) _)

omit [DecidableEq ι] in
/-- **Triple count** (proof of KMS Lemma A.2, the `A_{n,2}` term), with a factor 2 that the
paper's display does not have. -/
theorem sumTriple_le (d : ι → ι → ℕ) (hsymm : ∀ i j, d i j = d j i) {D : ℕ}
    (hD : ∀ i k, d i k ≤ D) (m : ℕ) (hC : 0 ≤ C) (hM : 0 ≤ M) (hθ : ∀ s, 0 ≤ θ s) :
    sumTriple C M p θ d m ≤ 2 * ∑ s ∈ range (D + 1), rho3 C M p θ s * shellCount d m s 1 := by
  set ρ := rho3 C M p θ
  have hρ : ∀ s, 0 ≤ ρ s := rho3_nonneg hC hM hθ
  let B : ι → ι → ι → ℝ := fun i j k ↦ if d i j ≤ m ∧ d i k ≤ d j k then ρ (d i k) else 0
  have hB0 : ∀ i j k, 0 ≤ B i j k := fun i j k ↦ by
    simp only [B]; split_ifs; exacts [hρ _, le_rfl]
  have hpt : ∀ i j k, j ∈ ball d m i → rho3' C M p θ d i j k ≤ B i j k + B j i k := by
    intro i j k hj
    have hj' : d i j ≤ m := (mem_filter.mp hj).2
    refine (min_le_left _ _).trans ?_
    unfold dist3
    rcases le_total (d i k) (d j k) with h | h
    · rw [min_eq_left h]
      have : B i j k = ρ (d i k) := ite_eq_left ⟨hj', h⟩
      linarith [hB0 j i k]
    · rw [min_eq_right h]
      have : B j i k = ρ (d j k) := ite_eq_left ⟨by rw [hsymm]; exact hj', h⟩
      linarith [hB0 i j k]
  have h1 : sumTriple C M p θ d m ≤ ∑ i, ∑ j, ∑ k, (B i j k + B j i k) := by
    unfold sumTriple
    refine sum_le_sum fun i _ ↦ ?_
    calc ∑ j ∈ ball d m i, ∑ k ∈ ball d m i, rho3' C M p θ d i j k
        ≤ ∑ j ∈ ball d m i, ∑ k, (B i j k + B j i k) :=
          sum_le_sum fun j hj ↦ (sum_le_sum fun k _ ↦ hpt i j k hj).trans
            (sum_le_sum_of_subset_of_nonneg (subset_univ _)
              fun k _ _ ↦ add_nonneg (hB0 _ _ _) (hB0 _ _ _))
      _ ≤ ∑ j, ∑ k, (B i j k + B j i k) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ ↦
            sum_nonneg fun k _ ↦ add_nonneg (hB0 _ _ _) (hB0 _ _ _)
  have h2 : ∑ i, ∑ j, ∑ k, (B i j k + B j i k) = 2 * ∑ i, ∑ j, ∑ k, B i j k := by
    simp_rw [sum_add_distrib]
    rw [sum_comm (f := fun i j ↦ ∑ k, B j i k)]; ring
  have h3 : ∑ i, ∑ j, ∑ k, B i j k = ∑ i, ∑ k, ρ (d i k) * (outer d m (d i k) i k : ℝ) := by
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [sum_ite_eq_outer d hsymm m i k, mul_comm]
  rw [h2, h3, sum_sum_eq_sum_shell d hD ρ (fun s i k ↦ (outer d m s i k : ℝ))] at h1
  simpa [shellCount] using h1

omit [DecidableEq ι] in
/-- **Quadruple count**, weighted by `ρ₄` and summed over `s`:
`S₄ ≤ 4 ∑_s ρ₄(s) ∑ᵢ ∑_{k ∈ N^∂(i;s)} |N(i;m) \ N(k;s−1)|²`. The paper bounds `|H_n(s, m)|` (the
number of quadruples of `S₄` at set distance `s`) for each `s` in the display leading to its
eq. (A.13); that count for a single `s` is not stated here. -/
theorem sumQuad_le (d : ι → ι → ℕ) (hsymm : ∀ i j, d i j = d j i) {D : ℕ}
    (hD : ∀ i k, d i k ≤ D) (m : ℕ) (hC : 0 ≤ C) (hM : 0 ≤ M) (hθ : ∀ s, 0 ≤ θ s) :
    sumQuad C M p θ d m ≤ 4 * ∑ s ∈ range (D + 1), rho4 C M p θ s * shellCount d m s 2 := by
  set ρ := rho4 C M p θ
  have hρ : ∀ s, 0 ≤ ρ s := rho4_nonneg hC hM hθ
  let Q : ι → ι → ι → ι → ℝ := fun i j k l ↦
    if d i j ≤ m ∧ d k l ≤ m ∧ d i k ≤ d j k ∧ d i k ≤ d i l then ρ (d i k) else 0
  have hQ0 : ∀ i j k l, 0 ≤ Q i j k l := fun i j k l ↦ by
    simp only [Q]; split_ifs; exacts [hρ _, le_rfl]
  have hpt : ∀ i j k l, d i j ≤ m → d k l ≤ m →
      ρ (dist4 d i j k l) ≤ Q i j k l + Q i j l k + Q j i k l + Q j i l k := by
    intro i j k l hij hkl
    have hji : d j i ≤ m := by rw [hsymm]; exact hij
    have hlk : d l k ≤ m := by rw [hsymm]; exact hkl
    have := hQ0 i j k l; have := hQ0 i j l k; have := hQ0 j i k l; have := hQ0 j i l k
    unfold dist4
    rcases (show (min (min (d i k) (d i l)) (min (d j k) (d j l)) = d i k ∧ d i k ≤ d j k ∧
        d i k ≤ d i l) ∨ (min (min (d i k) (d i l)) (min (d j k) (d j l)) = d i l ∧
        d i l ≤ d j l ∧ d i l ≤ d i k) ∨ (min (min (d i k) (d i l)) (min (d j k) (d j l)) = d j k ∧
        d j k ≤ d i k ∧ d j k ≤ d j l) ∨ (min (min (d i k) (d i l)) (min (d j k) (d j l)) = d j l ∧
        d j l ≤ d i l ∧ d j l ≤ d j k) by omega) with h | h | h | h
    · have e : Q i j k l = ρ (d i k) := ite_eq_left ⟨hij, hkl, h.2.1, h.2.2⟩
      rw [h.1]; linarith
    · have e : Q i j l k = ρ (d i l) := ite_eq_left ⟨hij, hlk, h.2.1, h.2.2⟩
      rw [h.1]; linarith
    · have e : Q j i k l = ρ (d j k) := ite_eq_left ⟨hji, hkl, h.2.1, h.2.2⟩
      rw [h.1]; linarith
    · have e : Q j i l k = ρ (d j l) := ite_eq_left ⟨hji, hlk, h.2.1, h.2.2⟩
      rw [h.1]; linarith
  have h1 : sumQuad C M p θ d m ≤
      ∑ i, ∑ j, ∑ k, ∑ l, (Q i j k l + Q i j l k + Q j i k l + Q j i l k) := by
    unfold sumQuad
    refine sum_le_sum fun i _ ↦ ?_
    rw [← sum_filter_add_sum_filter_not univ (fun j ↦ d i j ≤ m)]
    have hnn : ∀ j, 0 ≤ ∑ k, ∑ l, (Q i j k l + Q i j l k + Q j i k l + Q j i l k) := fun j ↦
      sum_nonneg fun k _ ↦ sum_nonneg fun l _ ↦ by
        linarith [hQ0 i j k l, hQ0 i j l k, hQ0 j i k l, hQ0 j i l k]
    refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun j _ ↦ hnn j)
    refine sum_le_sum fun j hj ↦ ?_
    have hij : d i j ≤ m := (mem_filter.mp hj).2
    refine sum_le_sum fun k _ ↦ ?_
    calc ∑ l ∈ ball d m k, ρ (dist4 d i j k l)
        ≤ ∑ l ∈ ball d m k, (Q i j k l + Q i j l k + Q j i k l + Q j i l k) :=
          sum_le_sum fun l hl ↦ hpt i j k l hij (mem_filter.mp hl).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun l _ _ ↦ by
          linarith [hQ0 i j k l, hQ0 i j l k, hQ0 j i k l, hQ0 j i l k]
  have h2 : ∑ i, ∑ j, ∑ k, ∑ l, (Q i j k l + Q i j l k + Q j i k l + Q j i l k) =
      4 * ∑ i, ∑ j, ∑ k, ∑ l, Q i j k l := by
    simp_rw [sum_add_distrib]
    have e1 : ∑ i, ∑ j, ∑ k, ∑ l, Q i j l k = ∑ i, ∑ j, ∑ k, ∑ l, Q i j k l := by
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
      exact Finset.sum_comm
    have e2 : ∑ i, ∑ j, ∑ k, ∑ l, Q j i k l = ∑ i, ∑ j, ∑ k, ∑ l, Q i j k l :=
      Finset.sum_comm
    have e3 : ∑ i, ∑ j, ∑ k, ∑ l, Q j i l k = ∑ i, ∑ j, ∑ k, ∑ l, Q i j k l := by
      rw [Finset.sum_comm]
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
      exact Finset.sum_comm
    rw [e1, e2, e3]; ring
  -- Sum out `j` and `l`.
  have h3 : ∑ i, ∑ j, ∑ k, ∑ l, Q i j k l =
      ∑ i, ∑ k, ρ (d i k) * ((outer d m (d i k) i k : ℝ) * (outer d m (d i k) k i : ℝ)) := by
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ ?_
    have e : ∀ j l, Q i j k l = (if d i j ≤ m ∧ d i k ≤ d j k then (1 : ℝ) else 0) *
        (if d k l ≤ m ∧ d k i ≤ d l i then ρ (d i k) else 0) := fun j l ↦ by
      rw [hsymm k i, hsymm l i]
      by_cases hA : d i j ≤ m <;> by_cases hB : d k l ≤ m <;> by_cases hC : d i k ≤ d j k <;>
        by_cases hD : d i k ≤ d i l <;> simp [Q, hA, hB, hC, hD]
    simp_rw [e, ← mul_sum, ← sum_mul]
    rw [sum_ite_eq_outer d hsymm m i k, sum_ite_eq_outer d hsymm m k i, hsymm k i]
    ring
  have h4 : ∑ i, ∑ k, ρ (d i k) * ((outer d m (d i k) i k : ℝ) * (outer d m (d i k) k i : ℝ)) ≤
      ∑ i, ∑ k, ρ (d i k) * (outer d m (d i k) i k : ℝ) ^ 2 := by
    have hsw : ∑ i, ∑ k, ρ (d i k) * (outer d m (d i k) k i : ℝ) ^ 2 =
        ∑ i, ∑ k, ρ (d i k) * (outer d m (d i k) i k : ℝ) ^ 2 := by
      rw [sum_comm]
      exact sum_congr rfl fun k _ ↦ sum_congr rfl fun i _ ↦ by rw [hsymm k i]
    have hle : ∑ i, ∑ k, ρ (d i k) * ((outer d m (d i k) i k : ℝ) * (outer d m (d i k) k i : ℝ))
        ≤ ∑ i, ∑ k, (ρ (d i k) * (outer d m (d i k) i k : ℝ) ^ 2 +
            ρ (d i k) * (outer d m (d i k) k i : ℝ) ^ 2) / 2 :=
      sum_le_sum fun i _ ↦ sum_le_sum fun k _ ↦ by
        have := hρ (d i k)
        have := mul_le_mul_of_nonneg_left (two_mul_le_add_sq (outer d m (d i k) i k : ℝ)
          (outer d m (d i k) k i : ℝ)) this
        nlinarith
    refine hle.trans (le_of_eq ?_)
    simp_rw [← sum_div, sum_add_distrib]
    rw [hsw]; ring
  have h5 := sum_sum_eq_sum_shell d hD ρ (fun s i k ↦ (outer d m s i k : ℝ) ^ 2)
  calc sumQuad C M p θ d m ≤ 4 * ∑ i, ∑ k, ρ (d i k) * (outer d m (d i k) i k : ℝ) ^ 2 := by
        rw [h2, h3] at h1; linarith
    _ = _ := by rw [h5]; rfl

end KMS
end ExperimentLib
