/-
Order statistics and the outer confidence interval for quantiles, Deng, Knoblich & Lu
(arXiv:1803.06336v4), Section 4.

`orderStat x r` is the `r`th order statistic `x₍ᵣ₎` of `n` observations (ties allowed, `1 ≤ r ≤ n`), defined as
the least observation `v` with `#{i : xᵢ ≤ v} ≥ r`. The exact duality

  `x₍ᵣ₎ ≤ q  ↔  r ≤ #{i : xᵢ ≤ q}`   (`orderStat_le_iff`)

turns the outer confidence interval into a statement about the count `n Ȳ = ∑ᵢ 1{xᵢ ≤ q}`:
`x₍L₎ ≤ q < x₍U₎ ↔ L ≤ n Ȳ < U` (`outerCI_iff`). It holds pointwise, so for any joint law of the
observations, clustered or not, the coverage of the outer interval is the probability that
`n Ȳ` lands in `[L, U)`. This is why the paper may swap the binomial variance `p(1 − p)/n` for the
Delta-method variance of eq. (6) when observations are clustered (pre-adjustment).
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Lattice
public import Mathlib.Data.Finset.Max

@[expose] public section

open Finset

namespace ExperimentLib
namespace DengKnoblichLu

variable {n : ℕ}

/-- `#{i : xᵢ ≤ q}`, `n` times the empirical CDF at `q` (the paper's `∑ Yᵢ`). -/
noncomputable def countLE (x : Fin n → ℝ) (q : ℝ) : ℕ := (univ.filter (fun i => x i ≤ q)).card

lemma countLE_mono (x : Fin n → ℝ) {a b : ℝ} (h : a ≤ b) : countLE x a ≤ countLE x b :=
  card_le_card (monotone_filter_right _ (by intro i _ hi; exact le_trans hi h))

/-- The candidate set `{xᵢ : #{j : xⱼ ≤ xᵢ} ≥ r}`. -/
noncomputable def orderStatSet (x : Fin n → ℝ) (r : ℕ) : Finset ℝ :=
  (univ.filter (fun i => r ≤ countLE x (x i))).image x

/-- The `r`th order statistic `x₍ᵣ₎`: the least observation with at least `r` observations at or
below it (`0` if `r > n`). -/
noncomputable def orderStat (x : Fin n → ℝ) (r : ℕ) : ℝ :=
  if h : (orderStatSet x r).Nonempty then (orderStatSet x r).min' h else 0

/-- For `1 ≤ r ≤ n` the candidate set is nonempty: the largest observation has count `n`. -/
lemma orderStatSet_nonempty (x : Fin n → ℝ) {r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    (orderStatSet x r).Nonempty := by
  have hu : (univ : Finset (Fin n)).Nonempty := by
    rw [univ_nonempty_iff]; exact ⟨⟨0, by omega⟩⟩
  obtain ⟨j, -, hmax⟩ := exists_max_image _ x hu
  refine ⟨x j, mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩⟩
  have : countLE x (x j) = n := by
    unfold countLE
    rw [filter_true_of_mem (fun i _ => hmax i (mem_univ _)), card_univ, Fintype.card_fin]
  omega

/-- **Order statistic and count duality**: for `1 ≤ r ≤ n`, `x₍ᵣ₎ ≤ q ↔ r ≤ #{i : xᵢ ≤ q}`. -/
theorem orderStat_le_iff (x : Fin n → ℝ) {r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) (q : ℝ) :
    orderStat x r ≤ q ↔ r ≤ countLE x q := by
  constructor
  · intro h
    unfold orderStat at h
    split_ifs at h with hne
    · obtain ⟨i, hi, hix⟩ := mem_image.mp ((orderStatSet x r).min'_mem hne)
      rw [mem_filter] at hi
      rw [← hix] at h
      exact le_trans hi.2 (countLE_mono x h)
    · exact absurd (orderStatSet_nonempty x hr hrn) hne
  · intro h
    have hS : (univ.filter (fun i => x i ≤ q)).Nonempty := by
      rw [← card_pos]; unfold countLE at h; omega
    obtain ⟨j, hj, hmax⟩ := exists_max_image _ x hS
    rw [mem_filter] at hj
    have hcount : countLE x q ≤ countLE x (x j) := by
      unfold countLE
      refine card_le_card fun i hi => ?_
      rw [mem_filter] at hi ⊢
      exact ⟨hi.1, hmax i (mem_filter.mpr hi)⟩
    have hmem : x j ∈ orderStatSet x r :=
      mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, le_trans h hcount⟩, rfl⟩
    have hne : (orderStatSet x r).Nonempty := ⟨_, hmem⟩
    unfold orderStat
    simp only [hne, ↓reduceDIte]
    exact le_trans ((orderStatSet x r).min'_le _ hmem) hj.2

/-- The strict form: `q < x₍ᵣ₎ ↔ #{i : xᵢ ≤ q} < r`. -/
theorem lt_orderStat_iff (x : Fin n → ℝ) {r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) (q : ℝ) :
    q < orderStat x r ↔ countLE x q < r := by
  rw [← not_le, orderStat_le_iff x hr hrn, not_le]

/-- **The outer confidence interval** (Section 4.2): `x₍L₎ ≤ q < x₍U₎` iff
`L ≤ #{i : xᵢ ≤ q} < U`, for any data, clustered or not. -/
theorem outerCI_iff (x : Fin n → ℝ) {L U : ℕ} (hL : 1 ≤ L) (hLn : L ≤ n) (hU : 1 ≤ U)
    (hUn : U ≤ n) (q : ℝ) :
    (orderStat x L ≤ q ∧ q < orderStat x U) ↔ (L ≤ countLE x q ∧ countLE x q < U) := by
  rw [orderStat_le_iff x hL hLn, lt_orderStat_iff x hU hUn]

/-- The coverage event of the outer interval, as a set of outcomes, is the event that the count
`n Ȳ = #{i : Xᵢ(ω) ≤ q}` lies in `[L, U)`, whatever the joint law of `X`. -/
theorem outerCI_event_eq {Ω : Type*} (X : Ω → Fin n → ℝ) {L U : ℕ} (hL : 1 ≤ L) (hLn : L ≤ n)
    (hU : 1 ≤ U) (hUn : U ≤ n) (q : ℝ) :
    {ω | orderStat (X ω) L ≤ q ∧ q < orderStat (X ω) U} =
      {ω | L ≤ countLE (X ω) q ∧ countLE (X ω) q < U} := by
  ext ω
  exact outerCI_iff (X ω) hL hLn hU hUn q

end DengKnoblichLu
end ExperimentLib
