/-
Wang, Bakhitov & Coey (arXiv:2410.09267v2), §2: the examples of edge-endogeneity bias.

* `htEndog`: the Horvitz–Thompson estimator on the realized graph, the bracket set to `0` when
  `𝓡_a(T) = ∅`. `erlPost`: the ERL estimator on the realized graph (the paper's `ERL_post` of
  §5, the term set to `0` for a unit with no realized edge).
* `erlPost_eq_htEndog`: with one randomization unit the two coincide (the claim before
  Example 1).
* `E_htEndog_and_tte` (**Example 1**): `E[μ̂_HT] = y ≠ 0 = μ`.
* `E_htEndog_eq_half_sub` (**Example 2, corrected**): `E[μ̂_HT] = (y₁ − y₂)/2`; the paper drops the
  `1/n_a` and prints `y₁ − y₂`. Biased iff `y₁ ≠ y₂`.
  `Ex2.E_htEndog_and_tte` adds the TTE and the bias claim, as does `Ex3.E_htEndog_and_tte`.
* `E_htEndog_eq_half` (**Example 3, corrected**): `E[μ̂_HT] = y₂/2`, not the printed `y₂/16`; the
  printed case values multiply by `p^{|𝓡_a|}` instead of dividing and drop `1/n_a`
  (`htEndog_cases`: all four values; at `T = (1, 1)` it is `y₁ + 2y₂`, not `y₁/2 + y₂/4`).
-/
module

public import ExperimentLib.Papers.WangBakhitovCoey.Unbiased

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace WangBakhitovCoey

open Bipartite (ind ind_true ind_false)

variable {A R : Type*} [Fintype A] [Fintype R] [DecidableEq R]

/-- The [Horvitz–Thompson estimator on the realized graph](goal) (§2). -/
noncomputable def htEndog (p : ℝ) (E : A → R → (R → Bool) → Bool) (Y : A → (R → Bool) → ℝ)
    (z : R → Bool) : ℝ :=
  (1 / (Fintype.card A : ℝ)) * ∑ a, Y a z *
    (if (realized E a z).Nonempty then
      (∏ r ∈ realized E a z, ind (z r)) / p ^ (realized E a z).card
        - (∏ r ∈ realized E a z, (1 - ind (z r))) / (1 - p) ^ (realized E a z).card
    else 0)

/-- The [ERL estimator on the realized (post-treatment) graph](goal) (§5, `ERL_post`), with
`x_a = ∑_r e_ar T_r/∑_r e_ar` and the term set to `0` for a unit with no realized edge. -/
noncomputable def erlPost (p : ℝ) (E : A → R → (R → Bool) → Bool) (Y : A → (R → Bool) → ℝ)
    (z : R → Bool) : ℝ :=
  (1 / (Fintype.card A : ℝ)) * ∑ a,
    (if (realized E a z).Nonempty then
      Y a z * ((∑ r ∈ realized E a z, ind (z r)) / (realized E a z).card - p)
        / (p * (1 - p) / (realized E a z).card)
    else 0)

/-- With [one randomization unit](hyp:R), [`ERL_post` equals HT on the realized graph](goal)
for [`0 < p < 1`](hyp:hp,hp1). -/
theorem erlPost_eq_htEndog {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (E : A → Unit → (Unit → Bool) → Bool)
    (Y : A → (Unit → Bool) → ℝ) (z : Unit → Bool) : erlPost p E Y z = htEndog p E Y z := by
  unfold erlPost htEndog
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hne : (realized E a z).Nonempty
  · have hR : realized E a z = {()} := by
      obtain ⟨x, hx⟩ := hne
      ext y; cases x; cases y; simpa using hx
    rw [if_pos hne, if_pos hne, hR]
    have hq : (1 - p) ≠ 0 := sub_ne_zero.2 hp1.ne'
    cases z () <;> simp <;> field_simp <;> ring
  · rw [if_neg hne, if_neg hne, mul_zero]

/-- Expectation under Bernoulli(`p`) on one randomization unit. -/
lemma E_unit {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (f : (Unit → Bool) → ℝ) :
    (bern p h0 h1).E f = p * f (fun _ => true) + (1 - p) * f (fun _ => false) := by
  have hf : ∀ z, f z = (fun b => f (fun _ => b)) (z ()) := by
    intro z; congr 1
  rw [(bern p h0 h1).E_congr hf]
  exact bernoulliDesign_E_treatInd (fun _ : Unit => p) (fun _ => h0) (fun _ => h1) ()
    (fun b => f (fun _ => b))

/-! ### Example 1 -/

namespace Ex1

/-- The edge exists iff `T₁ = 1`. -/
def E : Unit → Unit → (Unit → Bool) → Bool := fun _ _ z => z ()

/-- **Example 1.** With [a constant outcome `y`](hyp:y) and Bernoulli(1/2),
[`E[μ̂_HT] = y`, while the TTE is `0`](goal). -/
theorem E_htEndog_and_tte (y : ℝ) :
    (bern (1 / 2 : ℝ) (by norm_num) (by norm_num)).E (htEndog (1 / 2) E (fun _ _ => y)) = y
      ∧ tte (fun (_ : Unit) (_ : Unit → Bool) => y) = 0 := by
  refine ⟨?_, by simp [tte]⟩
  rw [E_unit]
  have h1 : realized E () (fun _ => true) = {()} := by ext x; simp [realized, E]
  have h0 : realized E () (fun _ => false) = ∅ := by ext x; simp [realized, E]
  simp [htEndog, h1, h0]
  ring

end Ex1

/-! ### Example 2 -/

namespace Ex2

/-- `r₁` links to `a₁` if `T₁ = 1` and to `a₂` otherwise. -/
def E : Fin 2 → Unit → (Unit → Bool) → Bool := fun a _ z => if a = 0 then z () else !z ()

/-- **Example 2, corrected.** With [constant outcomes `y₁`, `y₂`](hyp:y) and Bernoulli(1/2),
[`E[μ̂_HT] = (y₁ − y₂)/2`](goal) (the paper prints `y₁ − y₂`, dropping `1/n_a`). -/
theorem E_htEndog_eq_half_sub (y : Fin 2 → ℝ) :
    (bern (1 / 2 : ℝ) (by norm_num) (by norm_num)).E (htEndog (1 / 2) E (fun a _ => y a))
      = (y 0 - y 1) / 2 := by
  rw [E_unit]
  have h10 : realized E 0 (fun _ => true) = {()} := by ext x; simp [realized, E]
  have h11 : realized E 1 (fun _ => true) = ∅ := by ext x; simp [realized, E]
  have h00 : realized E 0 (fun _ => false) = ∅ := by ext x; simp [realized, E]
  have h01 : realized E 1 (fun _ => false) = {()} := by ext x; simp [realized, E]
  simp [htEndog, Fin.sum_univ_two, h10, h11, h00, h01]
  ring

/-- **Example 2, corrected, with its conclusion.** For [constant outcomes](hyp:y), [`E[μ̂_HT] =
(y₁ − y₂)/2`, the TTE is `0`, and HT is biased iff `y₁ ≠ y₂`](goal). -/
theorem E_htEndog_and_tte (y : Fin 2 → ℝ) :
    (bern (1 / 2 : ℝ) (by norm_num) (by norm_num)).E (htEndog (1 / 2) E (fun a _ => y a))
        = (y 0 - y 1) / 2
      ∧ tte (fun (a : Fin 2) (_ : Unit → Bool) => y a) = 0
      ∧ ((bern (1 / 2 : ℝ) (by norm_num) (by norm_num)).E (htEndog (1 / 2) E (fun a _ => y a))
          ≠ tte (fun (a : Fin 2) (_ : Unit → Bool) => y a) ↔ y 0 ≠ y 1) := by
  have h0 : tte (fun (a : Fin 2) (_ : Unit → Bool) => y a) = 0 := by simp [tte]
  refine ⟨E_htEndog_eq_half_sub y, h0, ?_⟩
  rw [E_htEndog_eq_half_sub, h0]
  constructor
  · intro h hy; exact h (by rw [hy]; ring)
  · intro h hy; exact h (by linarith)

end Ex2

/-! ### Example 3 -/

namespace Ex3

/-- Self-loops, plus a directed edge from `a₁` to `a₂` (so `a₂`'s outcome may depend on `T₁`)
iff `T₁ = 1`. -/
def E : Fin 2 → Fin 2 → (Fin 2 → Bool) → Bool := fun a r z =>
  if a = r then true else if a = 1 ∧ r = 0 then z 0 else false

lemma realized0 (z : Fin 2 → Bool) : realized E 0 z = {0} := by
  ext r; fin_cases r <;> simp [realized, E]

lemma realized1 (z : Fin 2 → Bool) : realized E 1 z = if z 0 then {0, 1} else {1} := by
  ext r; fin_cases r <;> cases h : z 0 <;> simp [realized, E, h]

/-- The estimator is linear in the assignment:
`μ̂_HT = [y₁(4T₁ − 2) + y₂(4T₂ + 2T₁ − 2)]/2`. -/
lemma htEndog_eq (y : Fin 2 → ℝ) (z : Fin 2 → Bool) :
    htEndog (1 / 2) E (fun a _ => y a) z
      = (y 0 * (4 * ind (z 0) - 2) + y 1 * (4 * ind (z 1) + 2 * ind (z 0) - 2)) / 2 := by
  unfold htEndog
  rw [Fin.sum_univ_two, realized0, realized1]
  cases h0 : z 0 <;> cases h1 : z 1 <;> simp [h0, h1] <;> ring

/-- **Example 3, corrected.** With [constant outcomes `y₁`, `y₂`](hyp:y) and independent
Bernoulli(1/2) treatments, [`E[μ̂_HT] = y₂/2`](goal), not the printed `y₂/16`. -/
theorem E_htEndog_eq_half (y : Fin 2 → ℝ) :
    (bern (1 / 2 : ℝ) (by norm_num) (by norm_num)).E (htEndog (1 / 2) E (fun a _ => y a))
      = y 1 / 2 := by
  set D := bern (R := Fin 2) (1 / 2 : ℝ) (by norm_num) (by norm_num)
  rw [D.E_congr (htEndog_eq y)]
  have hf : (fun z : Fin 2 → Bool => (y 0 * (4 * ind (z 0) - 2)
      + y 1 * (4 * ind (z 1) + 2 * ind (z 0) - 2)) / 2)
      = fun z => (2 * y 0 + y 1) * ind (z 0) + (2 * y 1 * ind (z 1) + (- y 0 - y 1)) := by
    funext z; ring
  rw [hf, FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_const_mul,
    FiniteDesign.E_const_mul, FiniteDesign.E_const, bern_E_ind, bern_E_ind]
  ring

/-- The printed case value at `T = (1, 1)` is wrong: [the estimator there is `y₁ + 2y₂`](goal),
not `y₁/2 + y₂/4`. -/
theorem htEndog_all_true (y : Fin 2 → ℝ) :
    htEndog (1 / 2) E (fun a _ => y a) (fun _ => true) = y 0 + 2 * y 1 := by
  rw [htEndog_eq]; simp; ring

/-- **Example 3's case values, corrected**: at `(T₁, T₂) = (0, 0), (0, 1), (1, 0), (1, 1)` [the
estimator is `−y₁ − y₂`, `−y₁ + y₂`, `y₁` and `y₁ + 2y₂`](goal). The printed values are
`−y₁/2 − y₂/2`, `−y₁/2 + y₂/2`, `y₁/2` and `y₁/2 + y₂/4`. -/
theorem htEndog_cases (y : Fin 2 → ℝ) (z : Fin 2 → Bool) :
    htEndog (1 / 2) E (fun a _ => y a) z
      = if z 0 then (if z 1 then y 0 + 2 * y 1 else y 0)
        else (if z 1 then -y 0 + y 1 else -y 0 - y 1) := by
  rw [htEndog_eq]
  cases z 0 <;> cases z 1 <;> simp <;> ring

/-- **Example 3, corrected, with its conclusion.** For [constant outcomes](hyp:y), [`E[μ̂_HT] =
y₂/2`, the TTE is `0`, and HT is biased iff `y₂ ≠ 0`](goal). -/
theorem E_htEndog_and_tte (y : Fin 2 → ℝ) :
    (bern (1 / 2 : ℝ) (by norm_num) (by norm_num)).E (htEndog (1 / 2) E (fun a _ => y a))
        = y 1 / 2
      ∧ tte (fun (a : Fin 2) (_ : Fin 2 → Bool) => y a) = 0
      ∧ ((bern (1 / 2 : ℝ) (by norm_num) (by norm_num)).E (htEndog (1 / 2) E (fun a _ => y a))
          ≠ tte (fun (a : Fin 2) (_ : Fin 2 → Bool) => y a) ↔ y 1 ≠ 0) := by
  have h0 : tte (fun (a : Fin 2) (_ : Fin 2 → Bool) => y a) = 0 := by simp [tte]
  refine ⟨E_htEndog_eq_half y, h0, ?_⟩
  rw [E_htEndog_eq_half, h0]
  constructor
  · intro h hy; exact h (by rw [hy]; ring)
  · intro h hy; exact h (by linarith)

end Ex3

end WangBakhitovCoey
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.WangBakhitovCoey.Ex1

@[deprecated (since := "2026-12-13")] alias example1 := E_htEndog_and_tte

end ExperimentLib.WangBakhitovCoey.Ex1

namespace ExperimentLib.WangBakhitovCoey.Ex2

@[deprecated (since := "2026-12-13")] alias example2 := E_htEndog_eq_half_sub

end ExperimentLib.WangBakhitovCoey.Ex2

namespace ExperimentLib.WangBakhitovCoey.Ex3

@[deprecated (since := "2026-12-13")] alias example3 := E_htEndog_eq_half
@[deprecated (since := "2026-12-13")] alias example3_case11 := htEndog_all_true

end ExperimentLib.WangBakhitovCoey.Ex3
