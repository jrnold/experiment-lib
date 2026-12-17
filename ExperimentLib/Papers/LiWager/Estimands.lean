/-
Li & Wager (arXiv:2007.13302v6), Proposition 1 (`prop:estimands`) as finite-`n` bounds.

The direct part: `|τ̄_DIR − (1/n)∑(fᵢ(1, π) − fᵢ(0, π))| ≤ Bπ(1 − π)(1/n)∑ 1/Nᵢ`
(`abs_ade_sub_le`, `abs_ade_sub_le_of_minDeg`). The indirect part:
`|τ̄_IND − (1/n)∑(πf'ⱼ(1, π) + (1 − π)f'ⱼ(0, π))| = O(B/√minᵢ Nᵢ)` (`abs_aie_sub_le`).
The graphon limits of the targets are not formalized.
-/
module

public import ExperimentLib.Papers.LiWager.Tools

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open Causalean.Experimentation.UnknownInterference (htEst htSummand)

namespace ExperimentLib

variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### Proposition `prop:estimands`: the direct part as a finite bound -/


/-- **Proposition `prop:estimands`, direct part, as a finite bound.** Under anonymous
interference and Bernoulli(`π`), `0 < π < 1`, every unit having a neighbor, if each response has
the second-order Taylor bound `|fᵢ(w, x) − fᵢ(w, π) − dᵢ(w)(x − π)| ≤ (B/2)(x − π)²` on `[0, 1]`
(implied by `|f''ᵢ| ≤ B`, Assumption 5), then
`|τ̄_DIR − (1/n) ∑ᵢ (fᵢ(1, π) − fᵢ(0, π))| ≤ B π(1 − π) · (1/n) ∑ᵢ 1/Nᵢ`. -/
theorem abs_ade_sub_le (G : Graph U) (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1)
    (hN : ∀ i, (G.N i).Nonempty) (f : U → Bool → ℝ → ℝ) (d : U → Bool → ℝ) (B : ℝ)
    (hT : ∀ i w x, 0 ≤ x → x ≤ 1 → |f i w x - f i w π - d i w * (x - π)| ≤ B / 2 * (x - π) ^ 2) :
    |ade (bernC π hπ0.le hπ1.le) (anonOutcome G f)
        - (1 / (Fintype.card U : ℝ)) * ∑ i, (f i true π - f i false π)|
      ≤ B * (π * (1 - π)) * ((1 / (Fintype.card U : ℝ)) * ∑ i, 1 / degR G i) := by
  set D := bernC (U := U) π hπ0.le hπ1.le with hD
  have hR : ∀ i w, |D.E (fun z => f i w (fracTreated G z i)) - f i w π|
      ≤ B / 2 * (π * (1 - π) / degR G i) := by
    intro i w
    have h1 : D.E (fun z => f i w (fracTreated G z i)) - f i w π
        = D.E (fun z => f i w (fracTreated G z i) - f i w π
            - d i w * (fracTreated G z i - π)) := by
      rw [D.E_sub, D.E_sub, D.E_const, D.E_const_mul,
        E_fracTreated_sub G π hπ0.le hπ1.le (hN i)]
      ring
    rw [h1, ← E_fracTreated_sub_sq G π hπ0.le hπ1.le (hN i), ← D.E_const_mul]
    exact Statistics.DesignBased.abs_E_le_E D (fun z => hT i w _ (fracTreated_mem_Icc G z i).1
      (fracTreated_mem_Icc G z i).2)
  have hsplit : ade D (anonOutcome G f)
        - (1 / (Fintype.card U : ℝ)) * ∑ i, (f i true π - f i false π)
      = (1 / (Fintype.card U : ℝ)) * ∑ i,
          ((D.E (fun z => f i true (fracTreated G z i)) - f i true π)
            - (D.E (fun z => f i false (fracTreated G z i)) - f i false π)) := by
    rw [lw_ade_anon, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [D.E_sub]
    ring
  have hn : (0 : ℝ) ≤ 1 / (Fintype.card U : ℝ) := by positivity
  rw [hsplit, abs_mul, abs_of_nonneg hn]
  calc 1 / (Fintype.card U : ℝ) * |∑ i, ((D.E (fun z => f i true (fracTreated G z i))
          - f i true π) - (D.E (fun z => f i false (fracTreated G z i)) - f i false π))|
      ≤ 1 / (Fintype.card U : ℝ) * ∑ i, (B * (π * (1 - π)) * (1 / degR G i)) := by
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hn
        refine Finset.sum_le_sum fun i _ => ?_
        refine (abs_sub _ _).trans ?_
        have := add_le_add (hR i true) (hR i false)
        calc _ ≤ B / 2 * (π * (1 - π) / degR G i) + B / 2 * (π * (1 - π) / degR G i) := this
          _ = B * (π * (1 - π)) * (1 / degR G i) := by ring
    _ = B * (π * (1 - π)) * ((1 / (Fintype.card U : ℝ)) * ∑ i, 1 / degR G i) := by
        rw [← Finset.mul_sum]
        ring

/-- **Proposition `prop:estimands`, direct part, with the minimum degree.** If every degree is at
least `m > 0` and `B ≥ 0`, the error is at most `B π(1 − π)/m ≤ B/(4m)` (the paper's
`O(B/minᵢ Nᵢ)`). -/
theorem abs_ade_sub_le_of_minDeg (G : Graph U) (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1)
    (m : ℝ) (hm : 0 < m) (hmN : ∀ i, m ≤ degR G i) (f : U → Bool → ℝ → ℝ)
    (d : U → Bool → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hT : ∀ i w x, 0 ≤ x → x ≤ 1 → |f i w x - f i w π - d i w * (x - π)| ≤ B / 2 * (x - π) ^ 2) :
    |ade (bernC π hπ0.le hπ1.le) (anonOutcome G f)
        - (1 / (Fintype.card U : ℝ)) * ∑ i, (f i true π - f i false π)|
      ≤ B * (π * (1 - π)) / m ∧ B * (π * (1 - π)) / m ≤ B / (4 * m) := by
  have hN : ∀ i, (G.N i).Nonempty := fun i => by
    have h := lt_of_lt_of_le hm (hmN i)
    unfold degR at h
    exact Finset.card_pos.mp (by exact_mod_cast h)
  have hpq : 0 ≤ π * (1 - π) := mul_nonneg hπ0.le (by linarith)
  have havg : (1 / (Fintype.card U : ℝ)) * ∑ i, 1 / degR G i ≤ 1 / m := by
    have hsum : ∑ i, 1 / degR G i ≤ ∑ _i : U, 1 / m :=
      Finset.sum_le_sum fun i _ => one_div_le_one_div_of_le hm (hmN i)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    rcases (Nat.cast_nonneg (Fintype.card U) : (0 : ℝ) ≤ Fintype.card U).eq_or_lt with h0 | h0
    · rw [← h0]; simp; positivity
    · calc (1 / (Fintype.card U : ℝ)) * ∑ i, 1 / degR G i
          ≤ (1 / (Fintype.card U : ℝ)) * ((Fintype.card U : ℝ) * (1 / m)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 1 / m := by field_simp
  refine ⟨(abs_ade_sub_le G π hπ0 hπ1 hN f d B hT).trans ?_, ?_⟩
  · calc B * (π * (1 - π)) * ((1 / (Fintype.card U : ℝ)) * ∑ i, 1 / degR G i)
        ≤ B * (π * (1 - π)) * (1 / m) := mul_le_mul_of_nonneg_left havg (mul_nonneg hB hpq)
      _ = B * (π * (1 - π)) / m := by ring
  · rw [div_le_div_iff₀ hm (by positivity)]
    nlinarith [sq_nonneg (π - 1 / 2), mul_nonneg hB hm.le]

/-! ### Proposition `prop:estimands`, indirect part -/

/-- The [remainder-Lipschitz condition](goal) on [response functions](hyp:f) with [slopes at
`π`](hyp:d) and [constant `B`](hyp:B): for `x, x' ∈ [0, 1]`,
`|fᵢ(w, x) − fᵢ(w, x') − dᵢ(w)(x − x')| ≤ B|x − x'|(|x − π| + |x' − π|)`. It follows from
Assumption 5's `|∂ₓ²fᵢ| ≤ B` with `dᵢ(w) = ∂ₓfᵢ(w, π)` (integrate `∂ₓfᵢ(w, t) − ∂ₓfᵢ(w, π)` from
`x'` to `x`); with `x' = π` it is the Taylor bound
`|fᵢ(w, x) − fᵢ(w, π) − dᵢ(w)(x − π)| ≤ B(x − π)²`. -/
def RemLip (f : U → Bool → ℝ → ℝ) (d : U → Bool → ℝ) (π B : ℝ) : Prop :=
  ∀ i w x x', 0 ≤ x → x ≤ 1 → 0 ≤ x' → x' ≤ 1 →
    |f i w x - f i w x' - d i w * (x - x')| ≤ B * |x - x'| * (|x - π| + |x' - π|)

omit [Fintype U] in
lemma pairEffect_anon_ne (G : Graph U) (f : U → Bool → ℝ → ℝ) {i j : U} (hij : i ≠ j)
    (z : U → Bool) :
    pairEffect (anonOutcome G f) i j z
      = f j (z j) (fracTreated G (Function.update z i true) j)
        - f j (z j) (fracTreated G (Function.update z i false) j) := by
  unfold pairEffect anonOutcome
  rw [Function.update_of_ne hij.symm, Function.update_of_ne hij.symm]

omit [Fintype U] in
/-- One neighbor's effect is `dⱼ(Wⱼ)/Nⱼ` up to `(B/Nⱼ)(2|Mⱼ/Nⱼ − π| + 2/Nⱼ)`. -/
lemma lw_pairEffect_approx (G : Graph U) (f : U → Bool → ℝ → ℝ) (d : U → Bool → ℝ) (π B : ℝ)
    (hL : RemLip f d π B) {i j : U} (hi : i ∈ G.N j) (z : U → Bool) :
    |pairEffect (anonOutcome G f) i j z - d j (z j) / degR G j|
      ≤ B / degR G j * (2 * |fracTreated G z j - π| + 2 / degR G j) := by
  have hij : i ≠ j := by rintro rfl; exact G.irrefl _ hi
  have hN : 0 < degR G j := degR_pos G ⟨i, hi⟩
  set N := degR G j
  set R := ∑ k ∈ (G.N j).erase i, treatInd k z
  set t := treatInd i z
  have ht : 0 ≤ t ∧ t ≤ 1 := by simp only [t, treatInd]; split_ifs <;> norm_num
  have hx1 : fracTreated G (Function.update z i true) j = (1 + R) / N := by
    unfold fracTreated; rw [numTreatedNbrs_update_mem G z hi]; simp [R, N]
  have hx0 : fracTreated G (Function.update z i false) j = R / N := by
    unfold fracTreated; rw [numTreatedNbrs_update_mem G z hi]; simp [R, N]
  have hX : fracTreated G z j = (t + R) / N := by
    unfold fracTreated; rw [numTreatedNbrs_split G z hi]
  have hm1 := fracTreated_mem_Icc G (Function.update z i true) j
  have hm0 := fracTreated_mem_Icc G (Function.update z i false) j
  have hLij := hL j (z j) _ _ hm1.1 hm1.2 hm0.1 hm0.2
  rw [hx1, hx0] at hLij
  rw [pairEffect_anon_ne G f hij, hx1, hx0, hX]
  have hdiff : (1 + R) / N - R / N = 1 / N := by field_simp; ring
  rw [hdiff, abs_of_pos (by positivity : (0 : ℝ) < 1 / N)] at hLij
  have hd : d j (z j) * (1 / N) = d j (z j) / N := by ring
  rw [hd] at hLij
  have hB : 0 ≤ B * (1 / N) := by
    have h0 : 0 ≤ B * (1 / N) * (|(1 + R) / N - π| + |R / N - π|) := (abs_nonneg _).trans hLij
    have hpos : 0 < |(1 + R) / N - π| + |R / N - π| := by
      have htri := abs_sub_le ((1 + R) / N) π (R / N)
      rw [hdiff, abs_sub_comm π, abs_of_pos (by positivity : (0 : ℝ) < 1 / N)] at htri
      exact lt_of_lt_of_le (by positivity) htri
    by_contra hneg
    exact absurd h0 (not_le.mpr (mul_neg_of_neg_of_pos (not_le.mp hneg) hpos))
  have hb1 : |(1 + R) / N - π| ≤ |(t + R) / N - π| + 1 / N := by
    have : (1 + R) / N - π = ((t + R) / N - π) + (1 - t) / N := by field_simp; ring
    rw [this]
    refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
    rw [abs_of_nonneg (by have := ht.2; positivity)]
    exact div_le_div_of_nonneg_right (by linarith) hN.le
  have hb0 : |R / N - π| ≤ |(t + R) / N - π| + 1 / N := by
    have : R / N - π = ((t + R) / N - π) + (-t) / N := by field_simp; ring
    rw [this]
    refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
    rw [abs_div, abs_of_pos hN, abs_neg, abs_of_nonneg ht.1]
    exact div_le_div_of_nonneg_right ht.2 hN.le
  calc |f j (z j) ((1 + R) / N) - f j (z j) (R / N) - d j (z j) / N|
      ≤ B * (1 / N) * (|(1 + R) / N - π| + |R / N - π|) := hLij
    _ ≤ B * (1 / N) * (2 * |(t + R) / N - π| + 2 / N) :=
        mul_le_mul_of_nonneg_left ((add_le_add hb1 hb0).trans (le_of_eq (by ring))) hB
    _ = B / N * (2 * |(t + R) / N - π| + 2 / N) := by ring

/-- **Proposition `prop:estimands`, indirect part, as a finite bound.** Under anonymous
interference and Bernoulli(`π`), `0 < π < 1`, with every unit having a neighbor and the
remainder-Lipschitz condition (Assumption 5) with `B ≥ 0`,
`|τ̄_IND − (1/n) ∑ⱼ (π dⱼ(1) + (1 − π) dⱼ(0))| ≤ B (1/n) ∑ⱼ (2√(π(1 − π)/Nⱼ) + 2/Nⱼ)`. -/
theorem abs_aie_sub_le (G : Graph U) (hN : ∀ i, (G.N i).Nonempty)
    (f : U → Bool → ℝ → ℝ) (d : U → Bool → ℝ) (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) (B : ℝ)
    (hB : 0 ≤ B) (hL : RemLip f d π B) :
    |aie (bernC π hπ0.le hπ1.le) (anonOutcome G f)
        - (1 / (Fintype.card U : ℝ)) * ∑ j, (π * d j true + (1 - π) * d j false)|
      ≤ B * ((1 / (Fintype.card U : ℝ))
          * ∑ j, (2 * Real.sqrt (π * (1 - π) / degR G j) + 2 / degR G j)) := by
  set D := bernC (U := U) π hπ0.le hπ1.le with hD
  set y := anonOutcome G f
  have hresp := lw_respectsGraph G f
  -- restrict the inner sum to neighbors, then swap
  have hrow : ∀ i, ∑ j ∈ univ.erase i, D.E (pairEffect y i j)
      = ∑ j ∈ G.N i, D.E (pairEffect y i j) := by
    intro i
    refine (Finset.sum_subset (fun j hj => Finset.mem_erase.mpr
      ⟨by rintro rfl; exact G.irrefl _ hj, Finset.mem_univ j⟩) ?_).symm
    intro j hj hjN
    rw [D.E_congr (fun z => hresp i j (Finset.ne_of_mem_erase hj).symm hjN z), D.E_const]
  have haie : aie D y = (1 / (Fintype.card U : ℝ)) * ∑ j, ∑ i ∈ G.N j, D.E (pairEffect y i j) := by
    unfold aie
    rw [Finset.sum_congr rfl fun i _ => hrow i, sum_nbr_swap G (fun i j => D.E (pairEffect y i j))]
  -- per-unit error
  have hunit : ∀ j, |∑ i ∈ G.N j, D.E (pairEffect y i j) - (π * d j true + (1 - π) * d j false)|
      ≤ B * (2 * Real.sqrt (π * (1 - π) / degR G j) + 2 / degR G j) := by
    intro j
    have hNj := degR_pos G (hN j)
    have hEd : D.E (fun z => d j (z j)) = π * d j true + (1 - π) * d j false :=
      E_coin_fun π hπ0.le hπ1.le j (d j)
    have hsum_d : ∑ _i ∈ G.N j, D.E (fun z => d j (z j) / degR G j)
        = D.E (fun z => d j (z j)) := by
      rw [Finset.sum_const, nsmul_eq_mul,
        D.E_congr (fun z => div_eq_mul_inv (d j (z j)) (degR G j)), D.E_mul_const]
      change degR G j * (D.E (fun z => d j (z j)) * (degR G j)⁻¹) = _
      field_simp
    have hsplit : ∑ i ∈ G.N j, D.E (pairEffect y i j) - (π * d j true + (1 - π) * d j false)
        = ∑ i ∈ G.N j, D.E (fun z => pairEffect y i j z - d j (z j) / degR G j) := by
      rw [← hEd, ← hsum_d, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => (D.E_sub _ _).symm
    rw [hsplit]
    have hEabs : D.E (fun z => |fracTreated G z j - π|) ≤ Real.sqrt (π * (1 - π) / degR G j) := by
      rw [← E_fracTreated_sub_sq G π hπ0.le hπ1.le (hN j)]
      exact lw_E_abs_le_sqrt D _
    calc |∑ i ∈ G.N j, D.E (fun z => pairEffect y i j z - d j (z j) / degR G j)|
        ≤ ∑ i ∈ G.N j, |D.E (fun z => pairEffect y i j z - d j (z j) / degR G j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ G.N j,
            D.E (fun z => B / degR G j * (2 * |fracTreated G z j - π| + 2 / degR G j)) :=
          Finset.sum_le_sum fun i hi => Statistics.DesignBased.abs_E_le_E D fun z =>
            lw_pairEffect_approx G f d π B hL hi z
      _ = degR G j * (B / degR G j * (2 * D.E (fun z => |fracTreated G z j - π|)
            + 2 / degR G j)) := by
          rw [Finset.sum_const, nsmul_eq_mul, D.E_const_mul, D.E_add, D.E_const_mul, D.E_const]
          rfl
      _ = B * (2 * D.E (fun z => |fracTreated G z j - π|) + 2 / degR G j) := by
          field_simp
      _ ≤ B * (2 * Real.sqrt (π * (1 - π) / degR G j) + 2 / degR G j) :=
          mul_le_mul_of_nonneg_left (by linarith) hB
  have hn : (0 : ℝ) ≤ 1 / (Fintype.card U : ℝ) := by positivity
  rw [haie, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hn]
  calc 1 / (Fintype.card U : ℝ) * |∑ j, (∑ i ∈ G.N j, D.E (pairEffect y i j)
        - (π * d j true + (1 - π) * d j false))|
      ≤ 1 / (Fintype.card U : ℝ)
          * ∑ j, B * (2 * Real.sqrt (π * (1 - π) / degR G j) + 2 / degR G j) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ => hunit j)) hn
    _ = B * ((1 / (Fintype.card U : ℝ))
          * ∑ j, (2 * Real.sqrt (π * (1 - π) / degR G j) + 2 / degR G j)) := by
        rw [← Finset.mul_sum]; ring

end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib

@[deprecated (since := "2026-12-13")] alias lw_prop_estimands_direct := abs_ade_sub_le
@[deprecated (since := "2026-12-13")] alias lw_prop_estimands_direct_min := abs_ade_sub_le_of_minDeg
@[deprecated (since := "2026-12-13")] alias lw_prop_estimands_indirect := abs_aie_sub_le

end ExperimentLib
