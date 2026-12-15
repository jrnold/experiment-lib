/-
Li & Wager (arXiv:2007.13302v6), Lemma 2 (`lemm:direct`) and Proposition 3
(`prop:function_mi_ni`), exact and finite-`n` parts.

* Lemma 2: the index swap (`lw_index_swap`, `lw_index_swap_of_nonempty`) and the exact seven-term
  decomposition of `τ̂ᴴᵀ − τ̄_DIR` (`htEst_sub_ade_decomp`). The `O_p(δ)` bound is in
  `DirectCLT.lean`.
* Proposition 3 as a second-moment bound (`E_sq_sum_dev_mul_frac_le`) and in the paper's form
  with Chebyshev (`avg_dev_mul_frac_bounds`).
* Lemma 2's linear coefficient `Rᵢ + Qᵢ` (`lwR`, `lwQ`, `lwLin`).
-/
module

public import ExperimentLib.Papers.LiWager.Tools
public import Causalean.Stat.FiniteDesign.Chebyshev
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open Causalean.Experimentation.UnknownInterference (htEst htSummand)

namespace ExperimentLib

variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### Lemma `lemm:direct`: the index swap -/

omit [Fintype U] in
/-- **The index swap of Lemma `lemm:direct`**, exactly and for every graph:
`∑ⱼ (Mⱼ/Nⱼ − π·1[Nⱼ > 0]) dⱼ = ∑ᵢ (Wᵢ − π) ∑_{j ∈ Nᵢ} dⱼ/Nⱼ`. -/
theorem lw_index_swap [Fintype U] (G : Graph U) (z : U → Bool) (π : ℝ) (d : U → ℝ) :
    ∑ j, (fracTreated G z j - (if (G.N j).Nonempty then π else 0)) * d j
      = ∑ i, (treatInd i z - π) * ∑ j ∈ G.N i, d j / degR G j := by
  have hj : ∀ j, (fracTreated G z j - (if (G.N j).Nonempty then π else 0)) * d j
      = ∑ i ∈ G.N j, (treatInd i z - π) * (d j / degR G j) := by
    intro j
    by_cases hN : (G.N j).Nonempty
    · rw [if_pos hN, fracTreated_sub G z π hN, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    · have he := Finset.not_nonempty_iff_eq_empty.mp hN
      simp [fracTreated, numTreatedNbrs, degR, he]
  simp only [hj, Finset.mul_sum]
  exact (sum_nbr_swap G (fun i j => (treatInd i z - π) * (d j / degR G j))).symm

omit [Fintype U] in
/-- **The index swap as displayed** (every unit has a neighbor):
`∑ⱼ (Mⱼ/Nⱼ − π) dⱼ = ∑ᵢ (Wᵢ − π) ∑_{j ∈ Nᵢ} dⱼ/Nⱼ`. -/
theorem lw_index_swap_of_nonempty [Fintype U] (G : Graph U) (hN : ∀ i, (G.N i).Nonempty)
    (z : U → Bool) (π : ℝ) (d : U → ℝ) :
    ∑ j, (fracTreated G z j - π) * d j
      = ∑ i, (treatInd i z - π) * ∑ j ∈ G.N i, d j / degR G j := by
  rw [← lw_index_swap]
  exact Finset.sum_congr rfl fun j _ => by rw [if_pos (hN j)]

/-! ### Lemma `lemm:direct`: the exact decomposition of `τ̂ᴴᵀ_DIR − τ̄_DIR` -/

/-- The [second-order Taylor remainder](goal) `rᵢ(w, x) = fᵢ(w, x) − fᵢ(w, π) − dᵢ(w)(x − π)
− sᵢ(w)(x − π)²/2` (eq. `taylor`) of [response functions](hyp:f) at [the design
probability](hyp:π), for [first](hyp:d) and [second](hyp:s) derivative values. The
decomposition below is an identity: no smoothness is needed. -/
noncomputable def taylorRem (f : U → Bool → ℝ → ℝ) (d s : U → Bool → ℝ) (π : ℝ) (i : U)
    (w : Bool) (x : ℝ) : ℝ :=
  f i w x - f i w π - d i w * (x - π) - s i w / 2 * (x - π) ^ 2

/-- **Lemma `lemm:direct`, exactly (eq. `lemma2_major_decompose`).** Under anonymous interference
and Bernoulli(`π`), `0 < π < 1`, with every unit having a neighbor, for every assignment and any
values `dᵢ(w)`, `sᵢ(w)` (in the paper `f'ᵢ(w, π)`, `f''ᵢ(w, π)`), `τ̂ᴴᵀ_DIR − τ̄_DIR` is the sum of
seven terms: the two linear terms of the lemma (the second after the index swap) and the five
remainders the paper bounds in probability. `rᶜ = r − E r`. -/
theorem htEst_sub_ade_decomp (G : Graph U) (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1)
    (hN : ∀ i, (G.N i).Nonempty) (f : U → Bool → ℝ → ℝ) (d s : U → Bool → ℝ)
    (z : U → Bool) :
    htEst (fun _ : U => π) (anonOutcome G f) z - ade (bernC π hπ0.le hπ1.le) (anonOutcome G f)
      = (1 / (Fintype.card U : ℝ)) *
          ∑ i, (treatInd i z - π) * (f i true π / π + f i false π / (1 - π))
      + (1 / (Fintype.card U : ℝ)) *
          ∑ i, (treatInd i z - π) * ∑ j ∈ G.N i, (d j true - d j false) / degR G j
      + (1 / (Fintype.card U : ℝ)) * ∑ i, (treatInd i z - π) * (fracTreated G z i - π)
          * (d i true / π + d i false / (1 - π))
      + (1 / (2 * (Fintype.card U : ℝ))) * ∑ i, (treatInd i z - π) * (fracTreated G z i - π) ^ 2
          * (s i true / π + s i false / (1 - π))
      + (1 / (Fintype.card U : ℝ)) * ∑ i, (treatInd i z - π)
          * (taylorRem f d s π i true (fracTreated G z i) / π
            + taylorRem f d s π i false (fracTreated G z i) / (1 - π))
      + (1 / (2 * (Fintype.card U : ℝ))) * ∑ i,
          ((fracTreated G z i - π) ^ 2 - π * (1 - π) / degR G i) * (s i true - s i false)
      + (1 / (Fintype.card U : ℝ)) * ∑ i,
          ((taylorRem f d s π i true (fracTreated G z i)
              - (bernC π hπ0.le hπ1.le).E (fun z' => taylorRem f d s π i true (fracTreated G z' i)))
            - (taylorRem f d s π i false (fracTreated G z i)
              - (bernC π hπ0.le hπ1.le).E
                  (fun z' => taylorRem f d s π i false (fracTreated G z' i)))) := by
  set D := bernC (U := U) π hπ0.le hπ1.le with hD
  have hp : π ≠ 0 := hπ0.ne'
  have hq : 1 - π ≠ 0 := sub_ne_zero.mpr hπ1.ne'
  have hEF : ∀ i w, D.E (fun z' => f i w (fracTreated G z' i))
      = f i w π + s i w / 2 * (π * (1 - π) / degR G i)
        + D.E (fun z' => taylorRem f d s π i w (fracTreated G z' i)) := by
    intro i w
    have hpt : ∀ z', f i w (fracTreated G z' i)
        = f i w π + d i w * (fracTreated G z' i - π) + s i w / 2 * (fracTreated G z' i - π) ^ 2
          + taylorRem f d s π i w (fracTreated G z' i) := fun z' => by unfold taylorRem; ring
    rw [D.E_congr hpt, D.E_add, D.E_add, D.E_add, D.E_const, D.E_const_mul, D.E_const_mul,
      E_fracTreated_sub G π hπ0.le hπ1.le (hN i), E_fracTreated_sub_sq G π hπ0.le hπ1.le (hN i),
      mul_zero, add_zero]
  have hade : ade D (anonOutcome G f) = (1 / (Fintype.card U : ℝ)) * ∑ i,
      ((f i true π + s i true / 2 * (π * (1 - π) / degR G i)
          + D.E (fun z' => taylorRem f d s π i true (fracTreated G z' i)))
        - (f i false π + s i false / 2 * (π * (1 - π) / degR G i)
          + D.E (fun z' => taylorRem f d s π i false (fracTreated G z' i)))) := by
    rw [lw_ade_anon]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [D.E_sub, hEF, hEF]
  have hs := lw_index_swap_of_nonempty G hN z π (fun j => d j true - d j false)
  beta_reduce at hs
  have h2 : ∀ g : U → ℝ, 1 / (2 * (Fintype.card U : ℝ)) * ∑ i, g i
      = 1 / (Fintype.card U : ℝ) * ∑ i, (1 / 2 * g i) := fun g => by
    rw [← Finset.mul_sum]; ring
  rw [hade, htEst_const_eq, ← hs, h2, h2]
  simp only [← mul_sub, ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  set e1 := D.E (fun z' => taylorRem f d s π i true (fracTreated G z' i))
  set e0 := D.E (fun z' => taylorRem f d s π i false (fracTreated G z' i))
  set x := fracTreated G z i
  set q := π * (1 - π) / degR G i
  unfold anonOutcome taylorRem
  by_cases h : z i
  · simp only [h, treatInd, if_true]
    field_simp
    ring
  · simp only [h, treatInd, Bool.false_eq_true, if_false]
    field_simp
    ring

/-! ### Proposition `prop:function_mi_ni` -/

/-- **Proposition `prop:function_mi_ni` as a second-moment bound.** Under Bernoulli(`π`), for
any functions `αᵢ` with `E[αᵢ(Mᵢ/Nᵢ)²] ≤ cᵢ`,
`E[(∑ᵢ (Wᵢ − π) αᵢ(Mᵢ/Nᵢ))²] ≤ ∑ᵢ (π(1 − π) + Nᵢ) cᵢ`. Pairs that are not neighbors contribute
nothing (`Wᵢ` is independent of the rest); neighbor pairs are bounded by AM–GM rather than the
paper's Cauchy–Schwarz. -/
theorem E_sq_sum_dev_mul_frac_le (G : Graph U) (π : ℝ) (h0 : 0 ≤ π) (h1 : π ≤ 1)
    (α : U → ℝ → ℝ) (c : U → ℝ)
    (hc : ∀ i, (bernC π h0 h1).E (fun z => α i (fracTreated G z i) ^ 2) ≤ c i) :
    (bernC π h0 h1).E (fun z => (∑ i, (treatInd i z - π) * α i (fracTreated G z i)) ^ 2)
      ≤ ∑ i, (π * (1 - π) + degR G i) * c i := by
  set D := bernC (U := U) π h0 h1 with hD
  set a : U → (U → Bool) → ℝ := fun i z => (treatInd i z - π) * α i (fracTreated G z i) with ha
  set e : U → ℝ := fun i => D.E (fun z => α i (fracTreated G z i) ^ 2) with he
  have hpq : 0 ≤ π * (1 - π) := mul_nonneg h0 (by linarith)
  have hdiag : ∀ i, D.E (fun z => a i z * a i z) = π * (1 - π) * e i := by
    intro i
    have := lw_E_coin_mul_indep π h0 h1 i (fun b => ((if b then (1 : ℝ) else 0) - π) ^ 2)
      (fun z => α i (fracTreated G z i) ^ 2) (fun z z' h => by
        rw [fracTreated_congr_of_not_mem G i h (G.irrefl i)])
    refine (D.E_congr fun z => ?_).trans (this.trans ?_)
    · simp only [ha, treatInd]; ring
    · simp only [if_true, Bool.false_eq_true, if_false, he]; ring
  have hoff : ∀ i j, j ≠ i → j ∉ G.N i → D.E (fun z => a i z * a j z) = 0 := by
    intro i j hji hj
    have hi : i ∉ G.N j := fun h => hj ((G.symm i j).mpr h)
    have := lw_E_coin_mul_indep π h0 h1 i (fun b => (if b then (1 : ℝ) else 0) - π)
      (fun z => α i (fracTreated G z i) * a j z) (fun z z' h => by
        simp only [ha]
        rw [fracTreated_congr_of_not_mem G i h (G.irrefl i),
          fracTreated_congr_of_not_mem G j h hi, treatInd_congr (h j hji)])
    refine (D.E_congr fun z => ?_).trans (this.trans ?_)
    · simp only [ha, treatInd]; ring
    · simp only [if_true, Bool.false_eq_true, if_false]; ring
  have hnbr : ∀ i j, D.E (fun z => a i z * a j z) ≤ (e i + e j) / 2 := by
    intro i j
    have hpt : ∀ z, a i z * a j z
        ≤ 1 / 2 * (α i (fracTreated G z i) ^ 2 + α j (fracTreated G z j) ^ 2) := by
      intro z
      have hεi := abs_treatInd_sub_le π h0 h1 i z
      have hεj := abs_treatInd_sub_le π h0 h1 j z
      have h2 := two_mul_le_add_sq |α i (fracTreated G z i)| |α j (fracTreated G z j)|
      rw [sq_abs, sq_abs] at h2
      calc a i z * a j z ≤ |a i z * a j z| := le_abs_self _
        _ = |treatInd i z - π| * |treatInd j z - π|
              * (|α i (fracTreated G z i)| * |α j (fracTreated G z j)|) := by
            simp only [ha, abs_mul]; ring
        _ ≤ 1 * 1 * (|α i (fracTreated G z i)| * |α j (fracTreated G z j)|) := by
            gcongr
        _ ≤ _ := by linarith
    refine (FiniteDesign.E_mono D hpt).trans (le_of_eq ?_)
    rw [D.E_const_mul, D.E_add]
    ring
  have hsq : D.E (fun z => (∑ i, a i z) ^ 2) = ∑ i, ∑ j, D.E (fun z => a i z * a j z) := by
    rw [D.E_congr (fun z => by rw [sq, Finset.sum_mul_sum]), D.E_sum]
    exact Finset.sum_congr rfl fun i _ => D.E_sum _ _
  have hrow : ∀ i, ∑ j, D.E (fun z => a i z * a j z)
      = D.E (fun z => a i z * a i z) + ∑ j ∈ G.N i, D.E (fun z => a i z * a j z) := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    refine (Finset.sum_subset (fun j hj => Finset.mem_erase.mpr
      ⟨by rintro rfl; exact G.irrefl _ hj, Finset.mem_univ j⟩) ?_).symm
    intro j hj hjN
    exact hoff i j (Finset.ne_of_mem_erase hj) hjN
  have hswap := sum_nbr_swap G (fun _ j => e j)
  simp only [Finset.sum_const, nsmul_eq_mul] at hswap
  change D.E (fun z => (∑ i, a i z) ^ 2) ≤ _
  rw [hsq]
  calc ∑ i, ∑ j, D.E (fun z => a i z * a j z)
      = ∑ i, (D.E (fun z => a i z * a i z) + ∑ j ∈ G.N i, D.E (fun z => a i z * a j z)) :=
        Finset.sum_congr rfl fun i _ => hrow i
    _ ≤ ∑ i, (π * (1 - π) * e i + ∑ j ∈ G.N i, (e i + e j) / 2) :=
        Finset.sum_le_sum fun i _ => add_le_add (le_of_eq (hdiag i))
          (Finset.sum_le_sum fun j _ => hnbr i j)
    _ = ∑ i, (π * (1 - π) + degR G i) * e i := by
        have hexp : ∀ i, ∑ j ∈ G.N i, (e i + e j) / 2
            = degR G i * e i / 2 + (∑ j ∈ G.N i, e j) / 2 := fun i => by
          rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          unfold degR; ring
        simp only [hexp, Finset.sum_add_distrib, ← Finset.sum_div, hswap]
        have hd : ∑ x, ((G.N x).card : ℝ) * e x = ∑ i, degR G i * e i := rfl
        rw [hd]
        simp only [add_mul, Finset.sum_add_distrib]
        ring
    _ ≤ ∑ i, (π * (1 - π) + degR G i) * c i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc i)
          (add_nonneg hpq (by unfold degR; positivity))

/-- Under Bernoulli(`π`), `E[(Wᵢ − π) αᵢ(Mᵢ/Nᵢ)] = 0`. -/
lemma lw_E_dev_mul_frac (G : Graph U) (π : ℝ) (h0 : 0 ≤ π) (h1 : π ≤ 1) (α : U → ℝ → ℝ)
    (i : U) : (bernC π h0 h1).E (fun z => (treatInd i z - π) * α i (fracTreated G z i)) = 0 := by
  have := lw_E_coin_mul_indep π h0 h1 i (fun b => (if b then (1 : ℝ) else 0) - π)
    (fun z => α i (fracTreated G z i)) (fun z z' h => by
      rw [fracTreated_congr_of_not_mem G i h (G.irrefl i)])
  refine ((bernC π h0 h1).E_congr fun z => by simp only [treatInd]).trans (this.trans ?_)
  simp only [if_true, Bool.false_eq_true, if_false]; ring

/-- **Proposition `prop:function_mi_ni`.** Under Bernoulli(`π`), with every degree at least
`m ≥ 1` and `E[αᵢ(Mᵢ/Nᵢ)²] ≤ K/Nᵢ²` (the paper's `CB²/Nᵢ²`), the average
`Sₙ = (1/n) ∑ᵢ (Wᵢ − π) αᵢ(Mᵢ/Nᵢ)` has mean zero, `E[Sₙ²] ≤ 2K/(n m)`, and
`Pr(|Sₙ| ≥ t) ≤ 2K/(n m t²)`: `Sₙ = O_p(√K/√(n m))`, the paper's `O_p(B/√(n minᵢ Nᵢ))`. -/
theorem avg_dev_mul_frac_bounds (G : Graph U) (π : ℝ) (h0 : 0 ≤ π) (h1 : π ≤ 1)
    (m : ℝ) (hm : 1 ≤ m) (hmN : ∀ i, m ≤ degR G i) (α : U → ℝ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hα : ∀ i, (bernC π h0 h1).E (fun z => α i (fracTreated G z i) ^ 2) ≤ K / degR G i ^ 2) :
    (bernC π h0 h1).E (fun z => (1 / (Fintype.card U : ℝ))
        * ∑ i, (treatInd i z - π) * α i (fracTreated G z i)) = 0
      ∧ (bernC π h0 h1).E (fun z => ((1 / (Fintype.card U : ℝ))
        * ∑ i, (treatInd i z - π) * α i (fracTreated G z i)) ^ 2)
          ≤ 2 * K / ((Fintype.card U : ℝ) * m)
      ∧ ∀ t : ℝ, 0 < t → (bernC π h0 h1).Pr (fun z => t ≤ |(1 / (Fintype.card U : ℝ))
          * ∑ i, (treatInd i z - π) * α i (fracTreated G z i)|)
          ≤ 2 * K / ((Fintype.card U : ℝ) * m * t ^ 2) := by
  set D := bernC (U := U) π h0 h1 with hD
  set n : ℝ := (Fintype.card U : ℝ)
  set S : (U → Bool) → ℝ := fun z => (1 / n) * ∑ i, (treatInd i z - π) * α i (fracTreated G z i)
  have hm0 : 0 < m := by linarith
  have hpq : π * (1 - π) ≤ 1 := by nlinarith
  have hpq0 : 0 ≤ π * (1 - π) := mul_nonneg h0 (by linarith)
  have hES : D.E S = 0 := by
    simp only [S]
    rw [D.E_const_mul, D.E_sum, Finset.sum_eq_zero fun i _ => lw_E_dev_mul_frac G π h0 h1 α i,
      mul_zero]
  have hsum := E_sq_sum_dev_mul_frac_le G π h0 h1 α (fun i => K / degR G i ^ 2) hα
  have hterm : ∀ i, (π * (1 - π) + degR G i) * (K / degR G i ^ 2) ≤ 2 * K / m := by
    intro i
    have hN := hmN i
    have hN0 : 0 < degR G i := lt_of_lt_of_le hm0 hN
    have hle : π * (1 - π) + degR G i ≤ 2 * degR G i := by linarith [hm.trans hN]
    calc (π * (1 - π) + degR G i) * (K / degR G i ^ 2)
        ≤ 2 * degR G i * (K / degR G i ^ 2) :=
          mul_le_mul_of_nonneg_right hle (div_nonneg hK (sq_nonneg _))
      _ = 2 * K / degR G i := by field_simp
      _ ≤ 2 * K / m := div_le_div_of_nonneg_left (by linarith) hm0 hN
  have hbig : D.E (fun z => (∑ i, (treatInd i z - π) * α i (fracTreated G z i)) ^ 2)
      ≤ n * (2 * K / m) := by
    refine hsum.trans ?_
    calc ∑ i, (π * (1 - π) + degR G i) * (K / degR G i ^ 2) ≤ ∑ _i : U, 2 * K / m :=
          Finset.sum_le_sum fun i _ => by simpa [mul_div_assoc] using hterm i
      _ = n * (2 * K / m) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hS2 : D.E (fun z => S z ^ 2) ≤ 2 * K / (n * m) := by
    have : ∀ z, S z ^ 2 = (1 / n) ^ 2 * (∑ i, (treatInd i z - π) * α i (fracTreated G z i)) ^ 2 :=
      fun z => by simp only [S]; ring
    rw [D.E_congr this, D.E_const_mul]
    rcases (show (0 : ℝ) ≤ n from Nat.cast_nonneg _).eq_or_lt with hn | hn
    · rw [← hn]; simp
    · calc (1 / n) ^ 2 * D.E (fun z => (∑ i, (treatInd i z - π) * α i (fracTreated G z i)) ^ 2)
          ≤ (1 / n) ^ 2 * (n * (2 * K / m)) := mul_le_mul_of_nonneg_left hbig (by positivity)
        _ = 2 * K / (n * m) := by field_simp
  refine ⟨hES, hS2, fun t ht => ?_⟩
  have hch := D.chebyshev S ht
  rw [hES] at hch
  simp only [sub_zero] at hch
  refine hch.trans ?_
  rw [FiniteDesign.Var_eq, hES]
  have : D.E (fun z => S z ^ 2) - 0 ^ 2 = D.E (fun z => S z ^ 2) := by ring
  rw [this, show 2 * K / (n * m * t ^ 2) = 2 * K / (n * m) / t ^ 2 by
    rw [div_div]]
  exact div_le_div_of_nonneg_right hS2 (by positivity)


/-! ### Lemma `lemm:direct` with an explicit `O_p` remainder -/

section DirectRemainder

variable (G : Graph U) (f : U → Bool → ℝ → ℝ) (d : U → Bool → ℝ) (π : ℝ)

/-- [`Rᵢ = fᵢ(1, π)/π + fᵢ(0, π)/(1 − π)`](goal) for [unit `i`](hyp:i). -/
noncomputable def lwR (i : U) : ℝ := f i true π / π + f i false π / (1 - π)

/-- [`Qᵢ = ∑_{j ∈ Nᵢ} (dⱼ(1) − dⱼ(0))/Nⱼ`](goal), the finite-graph form of the paper's `Qᵢ`,
for [unit `i`](hyp:i). -/
noncomputable def lwQ (i : U) : ℝ := ∑ j ∈ G.N i, (d j true - d j false) / degR G j

/-- [The linear term of Lemma `lemm:direct`](goal) `(1/n) ∑ᵢ (Wᵢ − π)(Rᵢ + Qᵢ)` under [an
assignment](hyp:z). -/
noncomputable def lwLin (z : U → Bool) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, (treatInd i z - π) * (lwR f π i + lwQ G d i)

/-- [Unit `i`'s share of `n(τ̂ᴴᵀ − linear term)`](goal) at [own treatment `w`](hyp:w) and
[treated fraction `x`](hyp:x). -/
noncomputable def lwPsi (i : U) (w : Bool) (x : ℝ) : ℝ :=
  f i w x * (if w then 1 / π else -(1 / (1 - π))) - ((if w then 1 else 0) - π) * lwR f π i
    - (d i true - d i false) * (x - π)

/-- `τ̂ᴴᵀ − (1/n) ∑ᵢ (Wᵢ − π)(Rᵢ + Qᵢ) = (1/n) ∑ᵢ Ψᵢ(Wᵢ, Mᵢ/Nᵢ)` (every unit has a neighbor). -/
lemma lw_ht_sub_lin (hN : ∀ i, (G.N i).Nonempty) (z : U → Bool) :
    htEst (fun _ : U => π) (anonOutcome G f) z - lwLin G f d π z
      = (1 / (Fintype.card U : ℝ)) * ∑ i, lwPsi f d π i (z i) (fracTreated G z i) := by
  have hswap := lw_index_swap_of_nonempty G hN z π (fun j => d j true - d j false)
  beta_reduce at hswap
  rw [htEst_const_eq, lwLin, ← mul_sub]
  congr 1
  simp only [lwQ, mul_add, Finset.sum_add_distrib, ← hswap]
  rw [sub_add_eq_sub_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold lwPsi anonOutcome treatInd
  cases z i <;> simp <;> ring

end DirectRemainder

omit [Fintype U] in
lemma fracTreated_sub_update (G : Graph U) (z : U → Bool) {i k : U} (hk : k ∈ G.N i)
    (a : Bool) :
    fracTreated G z i - fracTreated G (Function.update z k a) i
      = (treatInd k z - (if a then 1 else 0)) / degR G i := by
  unfold fracTreated
  rw [numTreatedNbrs_split G z hk, numTreatedNbrs_update_mem G z hk]
  ring

/-- **Flipping one coordinate of a local statistic.** For `F(W) = ∑ᵢ Ψᵢ(Wᵢ, Mᵢ/Nᵢ)`, changing
`Wₖ` changes unit `k`'s own term and the terms of `k`'s neighbors only. -/
lemma lw_local_flip (G : Graph U) (Ψ : U → Bool → ℝ → ℝ) (z : U → Bool) (k : U) (a : Bool) :
    (∑ i, Ψ i (z i) (fracTreated G z i))
        - ∑ i, Ψ i (Function.update z k a i) (fracTreated G (Function.update z k a) i)
      = (Ψ k (z k) (fracTreated G z k) - Ψ k a (fracTreated G z k))
        + ∑ i ∈ G.N k, (Ψ i (z i) (fracTreated G z i)
            - Ψ i (z i) (fracTreated G (Function.update z k a) i)) := by
  rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  congr 1
  · rw [Function.update_self, fracTreated_update_of_not_mem G z (G.irrefl k)]
  · have h : ∀ i ∈ univ.erase k,
        (Ψ i (z i) (fracTreated G z i)
          - Ψ i (Function.update z k a i) (fracTreated G (Function.update z k a) i))
        = (Ψ i (z i) (fracTreated G z i)
          - Ψ i (z i) (fracTreated G (Function.update z k a) i)) := fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [Finset.sum_congr rfl h]
    refine (Finset.sum_subset (fun i hi => Finset.mem_erase.mpr
      ⟨by rintro rfl; exact G.irrefl _ hi, Finset.mem_univ i⟩) fun i _ hiN => ?_).symm
    have hki : k ∉ G.N i := fun h => hiN ((G.symm i k).mp h)
    rw [fracTreated_update_of_not_mem G z hki, sub_self]

end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib

@[deprecated (since := "2026-12-13")] alias lw_lemma_direct_decomposition := htEst_sub_ade_decomp
@[deprecated (since := "2026-12-13")] alias lw_prop_function_mi_ni_sq := E_sq_sum_dev_mul_frac_le
@[deprecated (since := "2026-12-13")] alias lw_prop_function_mi_ni := avg_dev_mul_frac_bounds

end ExperimentLib
