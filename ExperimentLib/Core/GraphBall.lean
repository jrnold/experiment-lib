/-
M15c: hop balls `B_r(v)` in a `Graph`, and the restricted-growth condition of Ugander et al.
(2013, §4).

`ball r v` is the set of units within `r` hops of `v` (`B₀(v) = {v}`, `B₁(v)` the closed
neighborhood). `mem_ball_trans` is the triangle inequality and `mem_ball_comm` symmetry of the
hop distance. `RestrictedGrowth G κ` is Definition 4.1 (`|B_{r+1}(v)| ≤ κ |B_r(v)|` for all
`r > 0`), and `card_ball_le_pow` iterates it from radius one.
-/
module

public import ExperimentLib.Core.Exposure.Exposure
@[expose] public section

open scoped BigOperators
open Finset

namespace ExperimentLib

namespace Graph

variable {U : Type*} [DecidableEq U]

/-- For [a graph](hyp:G), [a radius](hyp:r) and [a unit](hyp:v), the [hop ball
`B_r(v)`](goal): the units within `r` hops of `v`. -/
def ball (G : Graph U) : ℕ → U → Finset U
  | 0, v => {v}
  | r + 1, v => (ball G r v).biUnion G.cnbhd

variable (G : Graph U)

@[simp] lemma ball_zero (v : U) : G.ball 0 v = {v} := rfl

lemma mem_ball_succ {r : ℕ} {v w : U} :
    w ∈ G.ball (r + 1) v ↔ ∃ u ∈ G.ball r v, w ∈ G.cnbhd u := by
  simp [ball]

lemma ball_one (v : U) : G.ball 1 v = G.cnbhd v := by
  ext w; simp [mem_ball_succ]

lemma mem_ball_self (r : ℕ) (v : U) : v ∈ G.ball r v := by
  induction r with
  | zero => simp
  | succ r ih => exact G.mem_ball_succ.mpr ⟨v, ih, G.mem_cnbhd_self v⟩

lemma ball_subset_succ (r : ℕ) (v : U) : G.ball r v ⊆ G.ball (r + 1) v :=
  fun u hu => G.mem_ball_succ.mpr ⟨u, hu, G.mem_cnbhd_self u⟩

lemma ball_mono {r s : ℕ} (h : r ≤ s) (v : U) : G.ball r v ⊆ G.ball s v := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans (G.ball_subset_succ _ v)

/-- The triangle inequality for hop distance. -/
lemma mem_ball_trans {r s : ℕ} {v u w : U} (hu : u ∈ G.ball r v) (hw : w ∈ G.ball s u) :
    w ∈ G.ball (r + s) v := by
  induction s generalizing w with
  | zero => simp at hw; subst hw; simpa using hu
  | succ s ih =>
    obtain ⟨x, hx, hwx⟩ := G.mem_ball_succ.mp hw
    exact G.mem_ball_succ.mpr ⟨x, ih hx, hwx⟩

lemma mem_ball_comm_aux {r : ℕ} {v u : U} (h : u ∈ G.ball r v) : v ∈ G.ball r u := by
  induction r generalizing u with
  | zero => simp at h; simp [h]
  | succ r ih =>
    obtain ⟨x, hx, hux⟩ := G.mem_ball_succ.mp h
    have hxu : x ∈ G.ball 1 u := by rw [ball_one]; exact G.mem_cnbhd_comm.mp hux
    have := G.mem_ball_trans hxu (ih hx)
    rwa [add_comm] at this

/-- Hop distance is symmetric. -/
lemma mem_ball_comm {r : ℕ} {v u : U} : u ∈ G.ball r v ↔ v ∈ G.ball r u :=
  ⟨G.mem_ball_comm_aux, G.mem_ball_comm_aux⟩

/-- **Definition 4.1 (restricted growth).** [A graph](hyp:G) is [restricted-growth with constant
`κ`](goal) if `|B_{r+1}(v)| ≤ κ |B_r(v)|` for every vertex `v` and every `r > 0`. -/
def RestrictedGrowth (κ : ℝ) : Prop :=
  ∀ (v : U) (r : ℕ), 1 ≤ r → ((G.ball (r + 1) v).card : ℝ) ≤ κ * (G.ball r v).card

lemma nonneg_of_restrictedGrowth {κ : ℝ} (h : G.RestrictedGrowth κ) (v : U) : 0 ≤ κ := by
  have h1 := h v 1 le_rfl
  have hpos : (0 : ℝ) < (G.ball (1 + 1) v).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨v, G.mem_ball_self _ v⟩
  by_contra hk
  push Not at hk
  have : κ * ((G.ball 1 v).card : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hk.le (Nat.cast_nonneg _)
  linarith

/-- Iterating restricted growth from radius one: `|B_{m+1}(v)| ≤ κ^m |B₁(v)|`. -/
lemma card_ball_le_pow {κ : ℝ} (h : G.RestrictedGrowth κ) (v : U) (m : ℕ) :
    ((G.ball (m + 1) v).card : ℝ) ≤ κ ^ m * (G.ball 1 v).card := by
  have hκ := G.nonneg_of_restrictedGrowth h v
  induction m with
  | zero => simp
  | succ m ih =>
    calc ((G.ball (m + 1 + 1) v).card : ℝ) ≤ κ * (G.ball (m + 1) v).card :=
          h v (m + 1) (by omega)
      _ ≤ κ * (κ ^ m * (G.ball 1 v).card) := mul_le_mul_of_nonneg_left ih hκ
      _ = κ ^ (m + 1) * (G.ball 1 v).card := by ring

end Graph

end ExperimentLib
