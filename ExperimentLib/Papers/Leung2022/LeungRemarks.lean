/-
M13i: two main-text computations of Leung (2022) that were not yet formalized.

* **Eq. (nointer).** Without interference (`Yᵢ(d) = Yᵢ(dᵢ)`), with each unit its own cluster,
  `Aᵢⱼ = 1{i = j}` and `mₙ = n`, the bias term of Theorem 4 is the classical
  `Rₙ = (1/n) ∑ᵢ (τᵢ − τ̄)²` (`leung_nointer`). The paper states this after Theorem 4 and points
  to Imbens and Rubin (2015, Theorem 6.2).
* **Remark "Necessity of rate condition".** On `ℤ²` with the sup metric, the number of lattice
  points at distance exactly `s ≥ 1` from a point is `8s` (`card_sphere`), and the number in the
  closed ball is `(2s + 1)²` (`card_box`). Any finite population of lattice units therefore has
  at most `8s` units at distance `s` from a given unit (`card_sphere_inter_le`), with equality
  when the population contains the whole ball.
-/
module

public import ExperimentLib.Papers.Leung2022.LeungVarEst

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Leung

/-! ### Eq. (nointer): the bias term without interference -/

section NoInterference

variable {U : Type*} [Fintype U] [DecidableEq U]

omit [Fintype U] [DecidableEq U] in
/-- The [outcomes without interference](goal) `Yᵢ(d) = Yᵢ(dᵢ)`, from
[treated outcomes `y₁`](hyp:y1) and [control outcomes `y₀`](hyp:y0). -/
def noInterf (y1 y0 : U → ℝ) (i : U) (d : U → Bool) : ℝ := if d i then y1 i else y0 i

omit [Fintype U] in
/-- With singleton clusters, the kernel is the identity: `Aᵢⱼ = 1{i = j}`. -/
lemma depA_singleton (i j : U) :
    depA (fun k : U => ({k} : Finset U)) i j = if i = j then 1 else 0 := by
  unfold depA
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- Without interference and with singleton clusters, `E Zᵢ = τᵢ = y₁ᵢ − y₀ᵢ`. -/
lemma E_expZ_noInterf (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (y1 y0 : U → ℝ) (i : U) :
    (design (C := U) p hp0.le hp1.le).E
        (expZ p id (fun k : U => ({k} : Finset U)) (noInterf y1 y0) i) = y1 i - y0 i := by
  have hpt : ∀ z : U → Bool, expZ p id (fun k : U => ({k} : Finset U)) (noInterf y1 y0) i z
      = (y1 i / p + y0 i / (1 - p)) * (if z i then 1 else 0) + -(y0 i / (1 - p)) := by
    intro z
    unfold expZ T1 T0 noInterf lift
    by_cases h : z i = true <;> simp [h] <;> ring
  rw [FiniteDesign.E_congr _ hpt, FiniteDesign.E_add, FiniteDesign.E_const_mul, E_ind,
    FiniteDesign.E_const]
  have : (1 : ℝ) - p ≠ 0 := by linarith
  field_simp
  ring

/-- **Eq. (nointer) of Leung (2022).** Without interference, with each unit its own cluster
(`Aᵢⱼ = 1{i = j}`) and `mₙ = n`, the bias term of Theorem 4 is
`Rₙ = (1/n) ∑ᵢ (τᵢ − τ̄)²` with `τᵢ = Yᵢ(1) − Yᵢ(0)` and `τ̄ = (1/n) ∑ τᵢ`. -/
theorem leung_nointer (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (y1 y0 : U → ℝ) :
    biasR p hp0 hp1 id (fun k : U => ({k} : Finset U)) (noInterf y1 y0) (Fintype.card U)
      = 1 / (Fintype.card U : ℝ) * ∑ i, ((y1 i - y0 i)
          - 1 / (Fintype.card U : ℝ) * ∑ j, (y1 j - y0 j)) ^ 2 := by
  have hhat : (design (C := U) p hp0.le hp1.le).E
    (expHat p id (fun k : U => ({k} : Finset U)) (noInterf y1 y0))
      = 1 / (Fintype.card U : ℝ) * ∑ j, (y1 j - y0 j) := by
    have : ∀ z, expHat p id (fun k : U => ({k} : Finset U)) (noInterf y1 y0) z
        = 1 / (Fintype.card U : ℝ) *
          ∑ j, expZ p id (fun k : U => ({k} : Finset U)) (noInterf y1 y0) j z := fun z => rfl
    rw [FiniteDesign.E_congr _ this, FiniteDesign.E_const_mul, FiniteDesign.E_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => E_expZ_noInterf p hp0 hp1 y1 y0 i)
  unfold biasR
  rw [hhat]
  simp only [depA_singleton, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  rw [Finset.sum_congr rfl fun i _ => by rw [E_expZ_noInterf p hp0 hp1 y1 y0 i]]
  have hc : (Fintype.card U : ℝ) / (Fintype.card U : ℝ) ^ 2 = 1 / (Fintype.card U : ℝ) := by
    rcases eq_or_ne (Fintype.card U : ℝ) 0 with h | h
    · simp [h]
    · field_simp
  rw [hc]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

end NoInterference

/-! ### Remark "Necessity of rate condition": lattice spheres have `8s` points -/

section Sphere

/-- The [closed sup-metric ball](goal) of [radius `s`](hyp:s) about the origin in `ℤ²`. -/
def box (s : ℕ) : Finset (ℤ × ℤ) := Finset.Icc (-(s : ℤ)) s ×ˢ Finset.Icc (-(s : ℤ)) s

/-- The [sup-metric sphere](goal) `{v ∈ ℤ² : max(|v₁|, |v₂|) = s}` of [radius `s`](hyp:s). -/
def sphere (s : ℕ) : Finset (ℤ × ℤ) := (box s).filter fun v => max |v.1| |v.2| = s

lemma mem_box (s : ℕ) (v : ℤ × ℤ) : v ∈ box s ↔ max |v.1| |v.2| ≤ s := by
  simp only [box, Finset.mem_product, Finset.mem_Icc, abs_eq_max_neg]
  omega

lemma mem_sphere (s : ℕ) (v : ℤ × ℤ) : v ∈ sphere s ↔ max |v.1| |v.2| = s := by
  rw [sphere, Finset.mem_filter, mem_box]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

/-- The ball of radius `s` has `(2s + 1)²` points. -/
theorem card_box (s : ℕ) : (box s).card = (2 * s + 1) ^ 2 := by
  simp only [box, Finset.card_product, Int.card_Icc, sq]
  congr 1 <;> omega

/-- **The `8s` count of Remark "Necessity of rate condition".** For `s ≥ 1`, exactly `8s`
points of `ℤ²` are at sup distance `s` from the origin. -/
theorem card_sphere (s : ℕ) (hs : 1 ≤ s) : (sphere s).card = 8 * s := by
  have hsd : sphere s = box s \ box (s - 1) := by
    ext v
    rw [mem_sphere, Finset.mem_sdiff, mem_box, mem_box, abs_eq_max_neg, abs_eq_max_neg,
      Nat.cast_sub hs]
    push_cast
    omega
  have hsub : box (s - 1) ⊆ box s := fun v hv => by
    rw [mem_box] at hv ⊢
    exact hv.trans (by exact_mod_cast Nat.sub_le s 1)
  rw [hsd, Finset.card_sdiff_of_subset hsub, card_box, card_box]
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring_nf
  omega

/-- **Remark "Necessity of rate condition", bound.** For any [finite set of lattice units
`N`](hyp:N) and [any unit `i`](hyp:i), at most `8s` units of `N` are at sup distance exactly
[`s ≥ 1`](hyp:hs) from `i`. -/
theorem card_sphere_inter_le (N : Finset (ℤ × ℤ)) (i : ℤ × ℤ) (s : ℕ) (hs : 1 ≤ s) :
    (N.filter fun j => max |j.1 - i.1| |j.2 - i.2| = s).card ≤ 8 * s := by
  rw [← card_sphere s hs]
  refine Finset.card_le_card_of_injOn (fun j => (j.1 - i.1, j.2 - i.2)) (fun j hj => ?_)
    (fun a _ b _ h => ?_)
  · have h := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
    rw [Finset.mem_coe, mem_sphere]
    exact h
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext (by linarith [h.1]) (by linarith [h.2])

end Sphere

end ExperimentLib.Leung
