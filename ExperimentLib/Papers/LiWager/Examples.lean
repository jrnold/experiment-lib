/-
Li & Wager (arXiv:2007.13302v6), Examples 1 and 2 of Section 5 (the variance inflation `E[Qᵢ²]`).

* Example 1 (additive interference): when `fᵢ'(1, π) = fᵢ'(0, π)` for every unit, the graph part
  `Qᵢ` of the linear coefficient vanishes on every graph (`lwQ_eq_zero_of_additive`), so `V = V₀`.
* Example 2 (disjoint communities, eq. `disjoint_bound`) on a step graphon: `[0, 1]` is cut into
  finitely many cells `c` of mass `p_c`, each in one community `com c`, and
  `G(c, d) = a₀(c)a₀(d) + 1{com c = com d} a(c)a(d)`. With `φ(d) = E[f'(1, π) − f'(0, π) | U ∈ d]`,
  `g(d) = ∑ₑ pₑ G(d, e)` and `Q(c) = ∑_d p_d G(c, d) φ(d)/g(d)`.
  The paper's step `Q(u) ≤ (a₀(u)/ā₀) E[φ] + (aₖ(u)/āₖ) E[φ; Iₖ]` needs `φ ≥ 0`: with `φ` of both
  signs the bound fails (`exQ_sq_bound_fails_of_neg_phi`: two cells, one community, `½E[Q²] = 1/2`
  against a right-hand side of `0`). With `φ ≥ 0` (and `a₀, a ≥ 0`) the bound holds
  (`half_E_exQ_sq_le`).

`Graphon.lean` proves both examples for general graphons.

Example 3 (the star graphon) is a limit in `η → 0`; it is checked by hand and numerically in
`tests/test_exact_li_wager.py`, not in Lean.
-/
module

public import ExperimentLib.Papers.LiWager.LemmaDirect

@[expose] public section

open scoped BigOperators
open Finset

namespace ExperimentLib

/-! ### Example 1 -/

/-- **Example 1 (additive interference).** If [`fⱼ'(1, π) = fⱼ'(0, π)` for every unit](hyp:hd),
[`Qᵢ = 0`](goal) on every graph. -/
theorem lwQ_eq_zero_of_additive {U : Type*} [DecidableEq U] (G : Graph U) (d : U → Bool → ℝ)
    (hd : ∀ j, d j true = d j false) (i : U) : lwQ G d i = 0 := by
  unfold lwQ
  exact Finset.sum_eq_zero fun j _ => by rw [hd j, sub_self, zero_div]

/-! ### Example 2 on a step graphon -/

section Example2

variable {ι K : Type*} [Fintype ι] [DecidableEq K]

/-- The [step graphon](goal) `G(c, d) = a₀(c)a₀(d) + 1{com c = com d} a(c)a(d)` from [the global
loadings](hyp:a0), [the community loadings](hyp:a) and [the community of each cell](hyp:com). -/
def exGraphon (a0 a : ι → ℝ) (com : ι → K) (c d : ι) : ℝ :=
  a0 c * a0 d + if com c = com d then a c * a d else 0

/-- [The expected degree](goal) `g(d) = ∑ₑ pₑ G(d, e)` under [cell masses](hyp:p). -/
def exDeg (p a0 a : ι → ℝ) (com : ι → K) (d : ι) : ℝ := ∑ e, p e * exGraphon a0 a com d e

/-- [The graph part of the linear coefficient](goal) `Q(c) = ∑_d p_d G(c, d) φ(d)/g(d)` for
[the mean derivative gap `φ`](hyp:φ). -/
noncomputable def exQ (p a0 a φ : ι → ℝ) (com : ι → K) (c : ι) : ℝ :=
  ∑ d, p d * exGraphon a0 a com c d * φ d / exDeg p a0 a com d

/-- `ā₀ = ∫ a₀`. -/
def exBar0 (p a0 : ι → ℝ) : ℝ := ∑ e, p e * a0 e

/-- `āₖ = ∫_{Iₖ} aₖ` for [community `k`](hyp:k). -/
def exBar (p a : ι → ℝ) (com : ι → K) (k : K) : ℝ := ∑ e, if k = com e then p e * a e else 0

/-- `∫_{Iₖ} φ` for [community `k`](hyp:k). -/
def exPhiOn (p φ : ι → ℝ) (com : ι → K) (k : K) : ℝ := ∑ e, if k = com e then p e * φ e else 0

/-- The paper's `g(d) = a₀(d)ā₀ + a(d)ā_{com d}`. -/
lemma exDeg_eq (p a0 a : ι → ℝ) (com : ι → K) (d : ι) :
    exDeg p a0 a com d = a0 d * exBar0 p a0 + a d * exBar p a com (com d) := by
  unfold exDeg exGraphon exBar0 exBar
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> ring

lemma div_le_inv_of_mul_le {x g b : ℝ} (hx : 0 ≤ x) (hb : 0 < b) (h : x * b ≤ g) :
    x / g ≤ 1 / b := by
  rcases eq_or_lt_of_le ((mul_nonneg hx hb.le).trans h) with hg | hg
  · rw [← hg, div_zero]; positivity
  · rw [div_le_div_iff₀ hg hb]; linarith

/-- **The pointwise step of Example 2, with `φ ≥ 0` added.** With [nonnegative cell masses,
loadings and `φ`](hyp:hp,ha0,ha,hφ) and [positive `ā₀`](hyp:hb0) and [`āₖ`](hyp:hb),
[`Q(c) ≤ (a₀(c)/ā₀) ∫φ + (a(c)/ā_{com c}) ∫_{I_{com c}} φ`](goal). -/
theorem exQ_le (p a0 a φ : ι → ℝ) (com : ι → K) (hp : ∀ c, 0 ≤ p c)
    (ha0 : ∀ c, 0 ≤ a0 c) (ha : ∀ c, 0 ≤ a c) (hφ : ∀ c, 0 ≤ φ c) (hb0 : 0 < exBar0 p a0)
    (hb : ∀ k, 0 < exBar p a com k) (c : ι) :
    exQ p a0 a φ com c ≤ a0 c / exBar0 p a0 * ∑ d, p d * φ d
      + a c / exBar p a com (com c) * exPhiOn p φ com (com c) := by
  unfold exQ exPhiOn
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d _ => ?_
  have hg := exDeg_eq p a0 a com d
  have hbd : 0 ≤ exBar p a com (com d) := (hb _).le
  have h1 : a0 d / exDeg p a0 a com d ≤ 1 / exBar0 p a0 :=
    div_le_inv_of_mul_le (ha0 d) hb0 (by rw [hg]; nlinarith [mul_nonneg (ha d) hbd])
  have hpφ : 0 ≤ p d * φ d := mul_nonneg (hp d) (hφ d)
  unfold exGraphon
  have e : p d * (a0 c * a0 d + (if com c = com d then a c * a d else 0)) * φ d
        / exDeg p a0 a com d
      = a0 c * (p d * φ d) * (a0 d / exDeg p a0 a com d)
        + (if com c = com d then a c * (p d * φ d) * (a d / exDeg p a0 a com d) else 0) := by
    split_ifs <;> ring
  rw [e]
  have t1 : a0 c * (p d * φ d) * (a0 d / exDeg p a0 a com d)
      ≤ a0 c / exBar0 p a0 * (p d * φ d) := by
    calc _ ≤ a0 c * (p d * φ d) * (1 / exBar0 p a0) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (ha0 c) hpφ)
      _ = _ := by ring
  refine add_le_add t1 ?_
  split_ifs with hcd
  · have h2 : a d / exDeg p a0 a com d ≤ 1 / exBar p a com (com c) := by
      rw [hcd]
      exact div_le_inv_of_mul_le (ha d) (hb _) (by
        rw [hg]; nlinarith [mul_nonneg (ha0 d) hb0.le])
    calc a c * (p d * φ d) * (a d / exDeg p a0 a com d)
        ≤ a c * (p d * φ d) * (1 / exBar p a com (com c)) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (ha c) hpφ)
      _ = _ := by ring
  · simp

/-- **Example 2 (eq. `disjoint_bound`), with `φ ≥ 0` added.** Under the hypotheses of
`exQ_le`, [`½ E[Q²] ≤ (E[a₀²]/ā₀²)(∫φ)² + ∑_c p_c (a(c)²/ā_{com c}²)(∫_{I_{com c}} φ)²`](goal).
The last sum is over cells; `half_integral_comQ_sq_le` states the paper's form, grouped by
community, for general types. -/
theorem half_E_exQ_sq_le (p a0 a φ : ι → ℝ) (com : ι → K) (hp : ∀ c, 0 ≤ p c)
    (ha0 : ∀ c, 0 ≤ a0 c) (ha : ∀ c, 0 ≤ a c) (hφ : ∀ c, 0 ≤ φ c) (hb0 : 0 < exBar0 p a0)
    (hb : ∀ k, 0 < exBar p a com k) :
    (1 / 2) * ∑ c, p c * exQ p a0 a φ com c ^ 2
      ≤ (∑ c, p c * a0 c ^ 2) / exBar0 p a0 ^ 2 * (∑ d, p d * φ d) ^ 2
        + ∑ c, p c * (a c ^ 2 / exBar p a com (com c) ^ 2 * exPhiOn p φ com (com c) ^ 2) := by
  have hQ0 : ∀ c, 0 ≤ exQ p a0 a φ com c := fun c => by
    unfold exQ
    refine Finset.sum_nonneg fun d _ => div_nonneg (mul_nonneg (mul_nonneg (hp d) ?_) (hφ d)) ?_
    · unfold exGraphon
      have := mul_nonneg (ha0 c) (ha0 d)
      split_ifs
      · nlinarith [mul_nonneg (ha c) (ha d)]
      · simpa using this
    · rw [exDeg_eq]
      exact add_nonneg (mul_nonneg (ha0 d) hb0.le) (mul_nonneg (ha d) (hb _).le)
  have hpt : ∀ c, p c * exQ p a0 a φ com c ^ 2
      ≤ 2 * (p c * (a0 c / exBar0 p a0 * ∑ d, p d * φ d) ^ 2
        + p c * (a c / exBar p a com (com c) * exPhiOn p φ com (com c)) ^ 2) := by
    intro c
    set X := a0 c / exBar0 p a0 * ∑ d, p d * φ d
    set Y := a c / exBar p a com (com c) * exPhiOn p φ com (com c)
    have hle := exQ_le p a0 a φ com hp ha0 ha hφ hb0 hb c
    have hsq : exQ p a0 a φ com c ^ 2 ≤ (X + Y) ^ 2 := pow_le_pow_left₀ (hQ0 c) hle 2
    have h2 : (X + Y) ^ 2 ≤ 2 * (X ^ 2 + Y ^ 2) := by nlinarith [sq_nonneg (X - Y)]
    nlinarith [hp c, mul_le_mul_of_nonneg_left (hsq.trans h2) (hp c)]
  have hsum := Finset.sum_le_sum fun c (_ : c ∈ (Finset.univ : Finset ι)) => hpt c
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have hA : ∑ c, p c * (a0 c / exBar0 p a0 * ∑ d, p d * φ d) ^ 2
      = (∑ c, p c * a0 c ^ 2) / exBar0 p a0 ^ 2 * (∑ d, p d * φ d) ^ 2 := by
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  have hB : ∑ c, p c * (a c / exBar p a com (com c) * exPhiOn p φ com (com c)) ^ 2
      = ∑ c, p c * (a c ^ 2 / exBar p a com (com c) ^ 2 * exPhiOn p φ com (com c) ^ 2) :=
    Finset.sum_congr rfl fun c _ => by ring
  rw [hA, hB] at hsum
  linarith

/-- **Example 2's bound fails without `φ ≥ 0`.** Two cells of mass `1/2` in one community, with
`a₀ = (1, 0)`, `a = (0, 1)` (so `G` is `1` within each cell and `0` across) and `φ = (1, −1)`:
then `g ≡ 1/2`, `Q = (1, −1)`, and [`½E[Q²] = 1/2`](goal) while [the right-hand side of
eq. `disjoint_bound` is `0`](goal): `∫φ = 0` and `∫_{I₁} φ = 0`. -/
theorem exQ_sq_bound_fails_of_neg_phi :
    (1 / 2 : ℝ) * ∑ c : Fin 2, (1 / 2 : ℝ) * exQ (fun _ => 1 / 2) ![1, 0] ![0, 1] ![1, -1]
        (fun _ => (0 : Fin 1)) c ^ 2 = 1 / 2
      ∧ (∑ c : Fin 2, (1 / 2 : ℝ) * (![1, 0] : Fin 2 → ℝ) c ^ 2)
            / exBar0 (fun _ => (1 / 2 : ℝ)) ![1, 0] ^ 2
            * (∑ d : Fin 2, (1 / 2 : ℝ) * (![1, -1] : Fin 2 → ℝ) d) ^ 2
          + ∑ c : Fin 2, (1 / 2 : ℝ) * ((![0, 1] : Fin 2 → ℝ) c ^ 2
            / exBar (fun _ => (1 / 2 : ℝ)) ![0, 1] (fun _ => (0 : Fin 1)) 0 ^ 2
            * exPhiOn (fun _ => (1 / 2 : ℝ)) ![1, -1] (fun _ => (0 : Fin 1)) 0 ^ 2) = 0 := by
  refine ⟨?_, ?_⟩
  · simp [exQ, exDeg, exGraphon, Fin.sum_univ_two]
    norm_num
  · simp [exBar0, exBar, exPhiOn, Fin.sum_univ_two]

end Example2

end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib

@[deprecated (since := "2026-12-13")] alias lw_example1_Q_zero := lwQ_eq_zero_of_additive
@[deprecated (since := "2026-12-13")] alias lw_example2_Q_le := exQ_le
@[deprecated (since := "2026-12-13")] alias lw_example2_bound := half_E_exQ_sq_le
@[deprecated (since := "2026-12-13")]
alias lw_example2_counterexample := exQ_sq_bound_fails_of_neg_phi

end ExperimentLib
