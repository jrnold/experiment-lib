/-
Park & Wager (arXiv:2604.24017v2), Appendix, Proposition S4 (`Mhop`) and the remark after it:
the Neyman Jackknife under `M`-hop interference on a graph is a network HAC estimator.

Shared algebra (also used by `NeweyWest.lean` for Proposition 10):

* `meanVal`, `centered`, `dropMean`: `ψ̄`, `xᵢ = ψᵢ − ψ̄` and `(n − |D|)⁻¹ ∑_{i ∉ D} ψᵢ`.
* `meanVal_sub_dropMean`: `ψ̄ − (n − |D|)⁻¹ ∑_{i ∉ D} ψᵢ = (n − |D|)⁻¹ ∑_{i ∈ D} xᵢ` if `|D| < n`.
* `haloKernel`, `sum_sq_meanVal_sub_dropMean`: `∑_ℓ (ψ̄ − f^{(−S_ℓ)})² = x'Kx` with
  `K_ij = ∑_ℓ 1{i, j ∈ D_ℓ}/(n − |D_ℓ|)²`.
* `pushLaw`: the law `q_A = #{ℓ : B(ℓ) = A}/n` of `S = B(ℓ)` for a uniform center `ℓ`;
  `inclProb_pushLaw`, `sEffIndep_pushLaw`, `njVar_pushLaw` (the Neyman Jackknife of this rule is
  `(1/s_eff) ∑_ℓ (f − g(B(ℓ)))²`).

Proposition S4, for a graph `G` on a finite vertex set (units are vertices, `N_i = B_M(i)`):

* `ball G r ℓ = B_r(ℓ) = {j : d_G(ℓ, j) ≤ r}`, with `d_G = G.edist` (`⊤` across components).
* `halo_ball`: the halo of `B_r(ℓ)` is `B_{r+M}(ℓ)` (S4 uses this when it calls the proxy
  "re-average over `i ∉ B_{r+M}(ℓ)`").
* `inclProb_ball`: `Pr(j ∈ S) = |B_r(j)|/n`; `sEffIndep_ball`, `sEff_ball`:
  `s_eff = min_ℓ |B_r(ℓ)|`.
* `mhop_njVar` (eq. (NJ_network_weights)): `V̂ = (1/min_ℓ |B_r(ℓ)|) x'Kx`. Added hypothesis: every
  `|B_{r+M}(ℓ)| < n`, without which the proxy `f^{(−S)}` averages over no units.
* `mhop_kernel_const` (the remark): if every `|B_{r+M}(ℓ)| = b`, then
  `K_ij = |B_{r+M}(i) ∩ B_{r+M}(j)|/(n − b)²`.
-/
module

public import ExperimentLib.Papers.NeymanJackknife.Local
public import Mathlib.Combinatorics.SimpleGraph.Metric
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace NeymanJackknife

/-! ### The drop-and-recompute identity -/

section Algebra

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- [The sample mean `ψ̄ = n⁻¹ ∑ᵢ ψᵢ`](goal) of [unit values](hyp:ψ). -/
noncomputable def meanVal (ψ : U → ℝ) : ℝ := (1 / (Fintype.card U : ℝ)) * ∑ i, ψ i

/-- [The centered values `xᵢ = ψᵢ − ψ̄`](goal) of [unit values](hyp:ψ). -/
noncomputable def centered (ψ : U → ℝ) (i : U) : ℝ := ψ i - meanVal ψ

/-- [The re-average over the units outside `D`](goal), `(n − |D|)⁻¹ ∑_{i ∉ D} ψᵢ`, of [unit
values](hyp:ψ) and [a halo](hyp:D). -/
noncomputable def dropMean (ψ : U → ℝ) (D : Finset U) : ℝ :=
  (1 / ((Fintype.card U : ℝ) - D.card)) * ∑ i ∈ Dᶜ, ψ i

omit [DecidableEq U] in
/-- `τ̂` evaluated at `w` is the sample mean of the values `ψᵢ(w)`. -/
lemma tauHat_eq_meanVal {ι : Type*} {α : ι → Type*}
    (ψ : U → (∀ i, α i) → ℝ) (w : ∀ i, α i) :
    tauHat ψ w = meanVal (fun i => ψ i w) := rfl

/-- The drop-and-recompute proxy evaluated at `w` is `dropMean` over the halo. -/
lemma dropProxy_eq_dropMean {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    (N : U → Finset ι)
    (ψ : U → (∀ i, α i) → ℝ) (A : Finset ι) (w : ∀ i, α i) :
    dropProxy N ψ A w = dropMean (fun i => ψ i w) (halo N A) := rfl

/-- **Drop-and-recompute identity** (proofs of Proposition 10 and S4). If [the halo misses some
unit](hyp:hD), [`ψ̄ − (n − |D|)⁻¹ ∑_{i ∉ D} ψᵢ = (n − |D|)⁻¹ ∑_{i ∈ D} (ψᵢ − ψ̄)`](goal). -/
theorem meanVal_sub_dropMean (ψ : U → ℝ) (D : Finset U) (hD : D.card < Fintype.card U) :
    meanVal ψ - dropMean ψ D
      = (1 / ((Fintype.card U : ℝ) - D.card)) * ∑ i ∈ D, centered ψ i := by
  have hlt : (D.card : ℝ) < Fintype.card U := by exact_mod_cast hD
  have hne : (Fintype.card U : ℝ) - D.card ≠ 0 := by linarith
  have hn : (Fintype.card U : ℝ) ≠ 0 := by
    have : (0 : ℝ) ≤ D.card := Nat.cast_nonneg _
    linarith
  have hsplit : ∑ i ∈ Dᶜ, ψ i = ∑ i, ψ i - ∑ i ∈ D, ψ i := by
    rw [← Finset.sum_compl_add_sum D]; ring
  unfold dropMean centered
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsplit]
  unfold meanVal
  field_simp
  ring

/-- [The weight matrix `K_ij = ∑_ℓ 1{i, j ∈ D_ℓ}/(n − |D_ℓ|)²`](goal) of [a family of
halos](hyp:D) (eq. (NJ_network_weights)). -/
noncomputable def haloKernel {L : Type*} [Fintype L] (D : L → Finset U) (i j : U) : ℝ :=
  ∑ ℓ, (if i ∈ D ℓ ∧ j ∈ D ℓ then 1 else 0) / ((Fintype.card U : ℝ) - (D ℓ).card) ^ 2

/-- **Quadratic form.** If [every halo misses some unit](hyp:hD), [`∑_ℓ (ψ̄ − (n − |D_ℓ|)⁻¹
∑_{i ∉ D_ℓ} ψᵢ)² = ∑_{i,j} K_ij xᵢ xⱼ`](goal) with `K = haloKernel D`. -/
theorem sum_sq_meanVal_sub_dropMean {L : Type*} [Fintype L] (ψ : U → ℝ) (D : L → Finset U)
    (hD : ∀ ℓ, (D ℓ).card < Fintype.card U) :
    ∑ ℓ, (meanVal ψ - dropMean ψ (D ℓ)) ^ 2
      = ∑ i, ∑ j, haloKernel D i j * centered ψ i * centered ψ j := by
  set x := centered ψ
  have h : ∀ ℓ, ((1 / ((Fintype.card U : ℝ) - (D ℓ).card)) * ∑ i ∈ D ℓ, x i) ^ 2
      = ∑ i, ∑ j, (if i ∈ D ℓ ∧ j ∈ D ℓ then 1 else 0)
          / ((Fintype.card U : ℝ) - (D ℓ).card) ^ 2 * x i * x j := by
    intro ℓ
    rw [← Fintype.sum_ite_mem (D ℓ) x, mul_pow, sq (∑ i, _), Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : i ∈ D ℓ <;> by_cases hj : j ∈ D ℓ <;> simp [hi, hj]
    ring
  calc ∑ ℓ, (meanVal ψ - dropMean ψ (D ℓ)) ^ 2
      = ∑ ℓ, ∑ i, ∑ j, (if i ∈ D ℓ ∧ j ∈ D ℓ then 1 else 0)
          / ((Fintype.card U : ℝ) - (D ℓ).card) ^ 2 * x i * x j :=
        Finset.sum_congr rfl fun ℓ _ => by rw [meanVal_sub_dropMean ψ _ (hD ℓ), h ℓ]
    _ = ∑ i, ∑ j, ∑ ℓ, (if i ∈ D ℓ ∧ j ∈ D ℓ then 1 else 0)
          / ((Fintype.card U : ℝ) - (D ℓ).card) ^ 2 * x i * x j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        unfold haloKernel
        rw [Finset.sum_mul, Finset.sum_mul]

end Algebra

/-! ### A uniform center: the law of `S = B(ℓ)` -/

section Push

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Type*} [Fintype C]

/-- [The law of `S = B(ℓ)` for `ℓ` uniform on the centers](goal), `q_A = #{ℓ : B(ℓ) = A}/n`, for
[a map from centers to subsets](hyp:B). Distinct centers may give the same subset. -/
noncomputable def pushLaw (B : C → Finset ι) (A : Finset ι) : ℝ :=
  (Finset.univ.filter (fun ℓ => B ℓ = A)).card / (Fintype.card C : ℝ)

omit [Fintype ι] in
lemma pushLaw_nonneg (B : C → Finset ι) (A : Finset ι) : 0 ≤ pushLaw B A := by
  unfold pushLaw; positivity

/-- [`∑_A q_A h(A) = n⁻¹ ∑_ℓ h(B(ℓ))`](goal) for [the law of `B(ℓ)`](hyp:B). -/
lemma sum_pushLaw_mul (B : C → Finset ι) (h : Finset ι → ℝ) :
    ∑ A, pushLaw B A * h A = (1 / (Fintype.card C : ℝ)) * ∑ ℓ, h (B ℓ) := by
  calc ∑ A, pushLaw B A * h A
      = ∑ A, ∑ ℓ, (1 / (Fintype.card C : ℝ)) * (if B ℓ = A then h A else 0) := by
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [pushLaw, Finset.natCast_card_filter, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        split_ifs <;> ring
    _ = ∑ ℓ, (1 / (Fintype.card C : ℝ)) * h (B ℓ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        rw [← Finset.mul_sum, Fintype.sum_ite_eq]
    _ = _ := (Finset.mul_sum _ _ _).symm

lemma pushLaw_sum_one [Nonempty C] (B : C → Finset ι) : ∑ A, pushLaw B A = 1 := by
  have h := sum_pushLaw_mul B (fun _ => (1 : ℝ))
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rw [h]
  have : (Fintype.card C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

/-- [`Pr(j ∈ S) = #{ℓ : j ∈ B(ℓ)}/n`](goal) when [`S = B(ℓ)`](hyp:B) with `ℓ` uniform. -/
lemma inclProb_pushLaw (B : C → Finset ι) (j : ι) :
    inclProb (pushLaw B) j
      = (Finset.univ.filter (fun ℓ => j ∈ B ℓ)).card / (Fintype.card C : ℝ) := by
  have h := sum_pushLaw_mul B (fun A => if j ∈ A then (1 : ℝ) else 0)
  rw [inclProb, Finset.sum_filter]
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [h, Finset.natCast_card_filter]
  ring

/-- **`s_eff` of a uniform center** (Theorem 11's formula). With centers the units and [`S =
B(ℓ)`](hyp:B), [`s_eff = m · min_j Pr(j ∈ S) = min_j #{ℓ : j ∈ B(ℓ)}`](goal). -/
lemma sEffIndep_pushLaw [Nonempty ι] (B : ι → Finset ι) :
    sEffIndep (pushLaw B)
      = Finset.univ.inf' Finset.univ_nonempty
          (fun j => ((Finset.univ.filter (fun ℓ => j ∈ B ℓ)).card : ℝ)) := by
  set c : ι → ℝ := fun j => ((Finset.univ.filter (fun ℓ => j ∈ B ℓ)).card : ℝ)
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hincl : inclProb (pushLaw B) = fun j => c j / Fintype.card ι :=
    funext fun j => inclProb_pushLaw B j
  rw [sEffIndep, hincl]
  apply le_antisymm
  · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty c
    rw [hj]
    calc (Fintype.card ι : ℝ) * Finset.univ.inf' Finset.univ_nonempty
           (fun j => c j / Fintype.card ι)
        ≤ Fintype.card ι * (c j / Fintype.card ι) :=
          mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ j)) hn.le
      _ = c j := by field_simp
  · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j => c j / Fintype.card ι)
    rw [hj]
    calc Finset.univ.inf' Finset.univ_nonempty c ≤ c j := Finset.inf'_le _ (Finset.mem_univ j)
      _ = Fintype.card ι * (c j / Fintype.card ι) := by field_simp

variable {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

omit [∀ i, DecidableEq (α i)] in
/-- **The Neyman Jackknife of a uniform center.** For [a product design](hyp:D) and [`S = B(ℓ)`
with `ℓ` uniform on the units, independent of `W`](hyp:B), [`V̂ = (m/s) ∑_A q_A (f − g(A))² =
(1/s) ∑_ℓ (f(W) − g(B(ℓ), W))²`](goal) for [any `s`](hyp:s). -/
theorem njVar_pushLaw [Nonempty ι] (D : ∀ i, FiniteDesign (α i)) (B : ι → Finset ι) (s : ℝ)
    (f : (∀ i, α i) → ℝ) (g : Finset ι → (∀ i, α i) → ℝ) (w : ∀ i, α i) :
    njVar (indepRule D (pushLaw B) (pushLaw_nonneg B) (pushLaw_sum_one B)) s f g w
      = (1 / s) * ∑ ℓ, (f w - g (B ℓ) w) ^ 2 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold njVar njSum
  simp only [indepRule]
  rw [sum_pushLaw_mul B (fun A => (f w - g A w) ^ 2), ← mul_assoc]
  congr 1
  rw [div_mul_div_comm, mul_one, mul_comm s, ← div_div, div_self hn]

end Push

/-! ### Proposition S4: balls in a graph -/

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- [The ball `B_r(ℓ) = {j : d_G(ℓ, j) ≤ r}`](goal) in [a graph](hyp:G), with `d_G` the extended
graph distance (`⊤` between components). -/
noncomputable def ball (G : SimpleGraph V) (r : ℕ) (ℓ : V) : Finset V :=
  Finset.univ.filter (fun j => G.edist ℓ j ≤ r)

omit [Fintype V] [DecidableEq V] in
/-- Splitting a walk: [if a walk from `u` to `v` has length at most `a + b`](hyp:hl), [some `w`
has `d(u, w) ≤ a` and `d(w, v) ≤ b`](goal). -/
lemma exists_edist_split {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (a b : ℕ), p.length ≤ a + b →
      ∃ w, G.edist u w ≤ a ∧ G.edist w v ≤ b
  | u, _, .nil, _, _, _ => ⟨u, by simp, by simp⟩
  | u, _, .cons h q, a, b, hl => by
    rcases a with _ | a
    · refine ⟨u, by simp, (SimpleGraph.edist_le (.cons h q)).trans ?_⟩
      exact_mod_cast (by simpa using hl)
    · obtain ⟨w, h1, h2⟩ := exists_edist_split q a b
        (by simp only [SimpleGraph.Walk.length_cons] at hl; omega)
      refine ⟨w, ?_, h2⟩
      calc G.edist u w ≤ G.edist u _ + G.edist _ w := G.edist_triangle
        _ ≤ 1 + a := add_le_add (by rw [SimpleGraph.edist_eq_one_iff_adj.mpr h]) h1
        _ = ((a + 1 : ℕ) : ℕ∞) := by push_cast; ring

/-- **Prop S4, halo.** Under [`M`-hop exposure `N_i = B_M(i)`](hyp:M), [the halo `{i : N_i ∩
B_r(ℓ) ≠ ∅}` of the ball `B_r(ℓ)` is `B_{r+M}(ℓ)`](goal). -/
theorem halo_ball (G : SimpleGraph V) (M r : ℕ) (ℓ : V) :
    halo (ball G M) (ball G r ℓ) = ball G (r + M) ℓ := by
  ext i
  simp only [halo, ball, Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_disjoint_iff]
  constructor
  · rintro ⟨j, hij, hlj⟩
    calc G.edist ℓ i ≤ G.edist ℓ j + G.edist j i := G.edist_triangle
      _ ≤ r + M := add_le_add hlj (by rw [SimpleGraph.edist_comm]; exact hij)
      _ = ((r + M : ℕ) : ℕ∞) := by push_cast; rfl
  · intro h
    have hne : G.edist ℓ i ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) h
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
    have hlen : p.length ≤ r + M := by
      rw [← hp] at h; exact_mod_cast h
    obtain ⟨j, h1, h2⟩ := exists_edist_split p r M hlen
    exact ⟨j, by rw [SimpleGraph.edist_comm]; exact h2, h1⟩

/-- `ℓ ∈ B_r(j) ↔ j ∈ B_r(ℓ)`: [the centers whose ball holds `j` form `B_r(j)`](goal). -/
lemma filter_mem_ball (G : SimpleGraph V) (r : ℕ) (j : V) :
    Finset.univ.filter (fun ℓ => j ∈ ball G r ℓ) = ball G r j := by
  ext ℓ
  simp [ball, SimpleGraph.edist_comm]

/-- **Prop S4, inclusion probabilities.** With [`S = B_r(ℓ)`](hyp:r), `ℓ` uniform, [`Pr(j ∈ S) =
|B_r(j)|/n`](goal). -/
theorem inclProb_ball (G : SimpleGraph V) (r : ℕ) (j : V) :
    inclProb (pushLaw (ball G r)) j = (ball G r j).card / (Fintype.card V : ℝ) := by
  rw [inclProb_pushLaw, filter_mem_ball]

/-- **Prop S4, `s_eff`** (Theorem 11's formula). With [`S = B_r(ℓ)`](hyp:r), `ℓ` uniform,
[`s_eff = m · min_j Pr(j ∈ S) = min_ℓ |B_r(ℓ)|`](goal). -/
theorem sEffIndep_ball [Nonempty V] (G : SimpleGraph V) (r : ℕ) :
    sEffIndep (pushLaw (ball G r))
      = Finset.univ.inf' Finset.univ_nonempty (fun ℓ => ((ball G r ℓ).card : ℝ)) := by
  rw [sEffIndep_pushLaw]
  simp only [filter_mem_ball]

variable {α : V → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

/-- **Prop S4, `s_eff` (Definition 6).** Under [a product design with nondegenerate
coordinates](hyp:hnd) (Bernoulli with `πᵢ ∈ (0, 1)`, say) and [`S = B_r(ℓ)`](hyp:r), `ℓ` uniform
and independent of `W`, [the spectral `s_eff` is `min_ℓ |B_r(ℓ)|`](goal) (Lemma 6). -/
theorem sEff_ball [Nonempty V] (D : ∀ i, FiniteDesign (α i))
    (hnd : ∀ j, ∃ φ : α j → ℝ, 0 < (D j).Var φ) (G : SimpleGraph V) (r : ℕ) :
    sEff (indepRule D (pushLaw (ball G r)) (pushLaw_nonneg _) (pushLaw_sum_one _))
      = Finset.univ.inf' Finset.univ_nonempty (fun ℓ => ((ball G r ℓ).card : ℝ)) := by
  rw [sEff_indepRule D _ _ _ hnd, sEffIndep_ball]

omit [∀ i, DecidableEq (α i)] in
/-- **Proposition S4 (`Mhop`), eq. (NJ_network_weights).** Under [a product design](hyp:D) with
[`M`-hop exposure `N_i = B_M(i)`](hyp:M), [`S = B_r(ℓ)`](hyp:r) for `ℓ` uniform and independent
of `W`, `τ̂ = n⁻¹ ∑ᵢ ψᵢ` for [any unit statistics](hyp:ψ), the drop-and-recompute proxy, and
[`|B_{r+M}(ℓ)| < n` for every `ℓ`](hyp:hb) (added: otherwise the proxy averages over no units),
[the Neyman Jackknife `(m/s_eff) ∑_A q_A (τ̂ − f^{(−A)})²` with Theorem 11's `s_eff` equals
`(1/min_ℓ |B_r(ℓ)|) ∑_{i,j} K_ij xᵢ xⱼ`, `K_ij = ∑_ℓ 1{i, j ∈ B_{r+M}(ℓ)}/(n − |B_{r+M}(ℓ)|)²`,
`xᵢ = ψᵢ − ψ̄`](goal). -/
theorem mhop_njVar [Nonempty V] (D : ∀ i, FiniteDesign (α i)) (G : SimpleGraph V) (M r : ℕ)
    (ψ : V → (∀ i, α i) → ℝ) (hb : ∀ ℓ, (ball G (r + M) ℓ).card < Fintype.card V)
    (w : ∀ i, α i) :
    njVar (indepRule D (pushLaw (ball G r)) (pushLaw_nonneg _) (pushLaw_sum_one _))
        (sEffIndep (pushLaw (ball G r))) (tauHat ψ) (dropProxy (ball G M) ψ) w
      = (1 / Finset.univ.inf' Finset.univ_nonempty (fun ℓ => ((ball G r ℓ).card : ℝ)))
        * ∑ i, ∑ j, haloKernel (ball G (r + M)) i j
            * centered (fun k => ψ k w) i * centered (fun k => ψ k w) j := by
  rw [njVar_pushLaw, sEffIndep_ball, ← sum_sq_meanVal_sub_dropMean (fun k => ψ k w) _ hb]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [tauHat_eq_meanVal, dropProxy_eq_dropMean, halo_ball]

omit [∀ i, DecidableEq (α i)] in
/-- **Prop S4, the first step of the proof**: [`V̂ = (1/min_ℓ |B_r(ℓ)|) ∑_ℓ (τ̂ −
f^{(−S_ℓ)})²`](goal), with no condition on the ball sizes. -/
theorem mhop_njVar_sum [Nonempty V] (D : ∀ i, FiniteDesign (α i)) (G : SimpleGraph V) (M r : ℕ)
    (ψ : V → (∀ i, α i) → ℝ) (w : ∀ i, α i) :
    njVar (indepRule D (pushLaw (ball G r)) (pushLaw_nonneg _) (pushLaw_sum_one _))
        (sEffIndep (pushLaw (ball G r))) (tauHat ψ) (dropProxy (ball G M) ψ) w
      = (1 / Finset.univ.inf' Finset.univ_nonempty (fun ℓ => ((ball G r ℓ).card : ℝ)))
        * ∑ ℓ, (tauHat ψ w - dropProxy (ball G M) ψ (ball G r ℓ) w) ^ 2 := by
  rw [njVar_pushLaw, sEffIndep_ball]

/-- **Remark after Prop S4.** If [every `B_{r+M}(ℓ)` has `b` elements](hyp:hb), then [`K_ij =
|B_{r+M}(i) ∩ B_{r+M}(j)|/(n − b)²`](goal). -/
theorem mhop_kernel_const (G : SimpleGraph V) (M r b : ℕ)
    (hb : ∀ ℓ, (ball G (r + M) ℓ).card = b) (i j : V) :
    haloKernel (ball G (r + M)) i j
      = (ball G (r + M) i ∩ ball G (r + M) j).card / ((Fintype.card V : ℝ) - b) ^ 2 := by
  have hset : Finset.univ.filter (fun ℓ => i ∈ ball G (r + M) ℓ ∧ j ∈ ball G (r + M) ℓ)
      = ball G (r + M) i ∩ ball G (r + M) j := by
    ext ℓ
    simp [ball, SimpleGraph.edist_comm]
  unfold haloKernel
  simp only [hb]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Finset.natCast_card_filter, hset]

end Graph

end NeymanJackknife
end ExperimentLib
