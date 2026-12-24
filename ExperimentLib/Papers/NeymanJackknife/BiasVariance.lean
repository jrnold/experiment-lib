/-
Park & Wager (arXiv:2604.24017v2), §5.2: bias and variance of the Neyman Jackknife over a
partition (eq. (two_stage_NJ)), Lemma 12 (`bias_var_delete`) and Corollary 13
(`bounded_deg_bv`). Finite product designs (`prodDesign D`) stand in for "independent entries".

* Eq. (two_stage_NJ) as an instance of Theorem 11: `qParts` (the law of a uniformly random part),
  `inclProb_qParts` (`Pr(j ∈ S) = 1/K`), `sEffIndep_qParts` (`s_eff = m/K`),
  `njSum_qParts` (`(m/s_eff) ∑_A Pr(S = A)(τ̂ − f^{(−A)})² = V̂`), `nj_conservative_parts`.
* Lemma 12, bias: `heteroP` (`H_P`), `heteroP_eq` (its two forms agree),
  `bias_var_delete_bias` (with `(νᵢ − 1)⁺`, no extra hypothesis), `bias_var_delete_bias_paper`
  (the printed form, under `Nᵢ ≠ ∅`), `bias_bound_counterexample` (the printed bound fails when
  some `Nᵢ = ∅`).
* Lemma 12, variance: `E_sq_sub_intOut_pair` (Efron–Stein pair form), `vHat_diff_sq_le`,
  `sum_xi_sq_le` (the `ξ`, `ζ` step), `bias_var_delete_var` (under `|D_k| < n`, which the
  paper's proxy needs to be defined).
* Corollary 13: `nu_le_card`, `nuStar_le_NStar`, `boundary` (`∂_P`), `sum_nu_sub_one_le`,
  `bounded_deg_bv` (explicit constants; no `Nᵢ ≠ ∅` needed), and for `Nᵢ ⊆ B₂(i)` in a graph of
  maximum degree `Δ`, `NStar_hStar_le_ball2` (`N_⋆, h_⋆ ≤ 1 + Δ + Δ²`).
* Shared with the versions on arbitrary measurable spaces (`BiasGeneral.lean`, which `Paper.lean`
  cites): `heteroVec_eq` and `bounded_deg_arith`, the arithmetic behind `heteroP_eq` and
  `bounded_deg_bv`.
-/
module

public import ExperimentLib.Statistics.DesignBased.Variance
public import ExperimentLib.Papers.NeymanJackknife.Local
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace NeymanJackknife

/-! ### Two facts about finite designs -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
  {U : Type*} [Fintype U] [DecidableEq U] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-! ### Eq. (two_stage_NJ) as an instance of Theorem 11 -/

section Parts

omit [DecidableEq ι] [Fintype κ] in
lemma mem_part (pt : ι → κ) (k : κ) (j : ι) : j ∈ part pt k ↔ pt j = k := by
  simp [part]

/-- [The law of `S = V_k` for a uniformly random label `k`](goal): `Pr(S = A) = |{k : V_k =
A}|/K`, for [a partition](hyp:pt). Empty parts are kept (they all give `S = ∅`). -/
noncomputable def qParts (pt : ι → κ) (A : Finset ι) : ℝ :=
  ((Finset.univ.filter (fun k => part pt k = A)).card : ℝ) / Fintype.card κ

lemma qParts_nonneg (pt : ι → κ) (A : Finset ι) : 0 ≤ qParts pt A := by
  unfold qParts; positivity

/-- [Averaging over `S` is averaging over the labels](goal): `∑_A Pr(S = A) g(A) = K⁻¹ ∑ₖ
g(V_k)`. -/
lemma sum_qParts_mul (pt : ι → κ) (g : Finset ι → ℝ) :
    ∑ A, qParts pt A * g A = (1 / (Fintype.card κ : ℝ)) * ∑ k, g (part pt k) := by
  rw [← Finset.sum_fiberwise Finset.univ (fun k => part pt k) (fun k => g (part pt k)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => g A) (fun k hk => by
    rw [(Finset.mem_filter.mp hk).2]), Finset.sum_const, nsmul_eq_mul, qParts]
  ring

/-- [Every coordinate lies in `S` with probability `1/K`](goal), for [a partition](hyp:pt). -/
lemma inclProb_qParts (pt : ι → κ) (j : ι) : inclProb (qParts pt) j = 1 / Fintype.card κ := by
  have h := sum_qParts_mul pt (fun A => if j ∈ A then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, mem_part, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte] at h
  rw [inclProb, Finset.sum_filter, h]

/-- [`s_eff = m/K`](goal) for [a uniformly random part](hyp:pt) (eq. (explicit_eff)). -/
lemma sEffIndep_qParts [Nonempty ι] (pt : ι → κ) :
    sEffIndep (qParts pt) = Fintype.card ι / Fintype.card κ := by
  have : inclProb (qParts pt) = fun _ => 1 / (Fintype.card κ : ℝ) :=
    funext (inclProb_qParts pt)
  rw [sEffIndep, this, Finset.inf'_const]
  ring

omit [∀ i, Fintype (α i)] in
/-- **Eq. (two_stage_NJ) is Definition 1 with `S` a uniformly random part.** With [`S` a
uniformly random part independent of `W`](hyp:pt) (`s_eff = m/K`), [`(m/s_eff) ∑_A Pr(S = A)(τ̂ −
f^{(−A)})² = ∑ₖ (τ̂ − f^{(−V_k)})²`](goal). -/
theorem njSum_qParts [Nonempty ι] (N : U → Finset ι) (pt : ι → κ) (ψ : U → (∀ i, α i) → ℝ)
    (w : ∀ i, α i) :
    (Fintype.card ι / sEffIndep (qParts pt)) * ∑ A,
    qParts pt A * (tauHat ψ w - dropProxy N ψ A w) ^ 2
      = vHatParts N pt ψ w := by
  have : Nonempty κ := ⟨pt (Classical.arbitrary ι)⟩
  have hK : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hm : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [sEffIndep_qParts, sum_qParts_mul (g := fun A => (tauHat ψ w - dropProxy N ψ A w) ^ 2),
    vHatParts]
  field_simp

/-- **Theorem 11 for eq. (two_stage_NJ).** Under [a product design](hyp:D), if [each `ψᵢ` depends
only on `W_{Nᵢ}`](hyp:hψ), then [`Var τ̂ ≤ E V̂`](goal) for `V̂ = ∑ₖ (τ̂ − f^{(−V_k)})²`. -/
theorem nj_conservative_parts [Nonempty ι] (D : ∀ i, FiniteDesign (α i)) (N : U → Finset ι)
    (pt : ι → κ) (ψ : U → (∀ i, α i) → ℝ) (hψ : ∀ i, DependsOn (N i) (ψ i)) :
    (prodDesign D).Var (tauHat ψ) ≤ (prodDesign D).E (vHatParts N pt ψ) := by
  have : Nonempty κ := ⟨pt (Classical.arbitrary ι)⟩
  have hs : 0 < sEffIndep (qParts pt) := by
    rw [sEffIndep_qParts]
    exact div_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  have h := nj_conservative_indep_min D (qParts pt) (qParts_nonneg pt) hs (tauHat ψ)
    (dropProxy N ψ) (dropProxy_computable N ψ hψ)
  exact h.trans (le_of_eq ((prodDesign D).E_congr fun w => njSum_qParts N pt ψ w))

end Parts

/-! ### Lemma 12: notation -/

section Notation

variable (D : ∀ i, FiniteDesign (α i))

/-- [`τᵢ = E ψᵢ`](goal) for [unit statistics](hyp:ψ) (`Yᵢ(1) − Yᵢ(0)` for the IPW `ψᵢ`). -/
noncomputable def tauI (ψ : U → (∀ i, α i) → ℝ) (i : U) : ℝ := (prodDesign D).E (ψ i)

/-- [`τ = n⁻¹ ∑ᵢ τᵢ`](goal). -/
noncomputable def tauAll (ψ : U → (∀ i, α i) → ℝ) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, tauI D ψ i

/-- [`τ̄_{−k} = (n − |D_k|)⁻¹ ∑_{i ∉ D_k} τᵢ`](goal). -/
noncomputable def tauDrop (N : U → Finset ι) (pt : ι → κ) (ψ : U → (∀ i, α i) → ℝ) (k : κ) : ℝ :=
  (1 / ((Fintype.card U : ℝ) - (halo N (part pt k)).card)) * ∑ i ∈ (halo N (part pt k))ᶜ, tauI D ψ i

/-- [The heterogeneity term `H_P = ∑ₖ (τ̄_{−k} − τ)²`](goal) of Lemma 12. -/
noncomputable def heteroP (N : U → Finset ι) (pt : ι → κ) (ψ : U → (∀ i, α i) → ℝ) : ℝ :=
  ∑ k, (tauDrop D N pt ψ k - tauAll D ψ) ^ 2

/-- [The coefficient `n⁻¹ b_{ki}` of `ψᵢ` in `𝒵_k = τ̂ − f^{(−V_k)}`](goal): `1/n` on `D_k`, `1/n −
1/(n − |D_k|)` off it. -/
noncomputable def coef (N : U → Finset ι) (pt : ι → κ) (k : κ) (i : U) : ℝ :=
  if i ∈ halo N (part pt k) then 1 / (Fintype.card U : ℝ)
  else 1 / (Fintype.card U : ℝ) - 1 / ((Fintype.card U : ℝ) - (halo N (part pt k)).card)

omit [∀ i, Fintype (α i)] [Fintype κ] in
/-- [`𝒵_k = n⁻¹ ∑ᵢ b_{ki} ψᵢ`](goal). -/
lemma zPart_eq (N : U → Finset ι) (pt : ι → κ) (ψ : U → (∀ i, α i) → ℝ) (k : κ)
    (w : ∀ i, α i) :
    tauHat ψ w - dropProxy N ψ (part pt k) w = ∑ i, coef N pt k i * ψ i w := by
  set Dk := halo N (part pt k)
  have h1 : ∑ i, ψ i w = ∑ i ∈ Dk, ψ i w + ∑ i ∈ Dkᶜ, ψ i w :=
    (Finset.sum_add_sum_compl Dk _).symm
  have h2 : ∑ i, coef N pt k i * ψ i w
      = ∑ i ∈ Dk, (1 / (Fintype.card U : ℝ)) * ψ i w
        + ∑ i ∈ Dkᶜ, (1 / (Fintype.card U : ℝ) - 1 / ((Fintype.card U : ℝ) - Dk.card)) * ψ i w := by
    rw [← Finset.sum_add_sum_compl Dk]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by simp only [coef, Dk] at hi ⊢; simp [hi]
    · exact Finset.sum_congr rfl fun i hi => by
        simp only [coef, Dk] at hi ⊢; simp [Finset.mem_compl.mp hi]
  rw [h2, tauHat, dropProxy, h1]
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

omit [Fintype κ] in
/-- [`E 𝒵_k = τ − τ̄_{−k}`](goal). -/
lemma E_zPart (N : U → Finset ι) (pt : ι → κ) (ψ : U → (∀ i, α i) → ℝ) (k : κ) :
    (prodDesign D).E (fun w => tauHat ψ w - dropProxy N ψ (part pt k) w)
      = tauAll D ψ - tauDrop D N pt ψ k := by
  unfold tauHat dropProxy tauAll tauDrop tauI
  rw [FiniteDesign.E_sub, FiniteDesign.E_const_mul, FiniteDesign.E_const_mul, FiniteDesign.E_sum,
    FiniteDesign.E_sum]

lemma sum_compl_eq_mul (x : U → ℝ) (S : Finset U) :
    ∑ i ∈ Sᶜ, x i
      = ((Fintype.card U : ℝ) - S.card) *
      ((1 / ((Fintype.card U : ℝ) - S.card)) * ∑ i ∈ Sᶜ, x i) := by
  have hcard : ((Sᶜ).card : ℝ) = (Fintype.card U : ℝ) - S.card := by
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ _)]
  rcases eq_or_ne ((Fintype.card U : ℝ) - S.card) 0 with h | h
  · rw [← hcard] at h
    have : Sᶜ = ∅ := Finset.card_eq_zero.mp (by exact_mod_cast h)
    simp [this]
  · field_simp

/-- [`∑ₖ (t̄_{−k} − t̄)²`](goal) for [unit means `t`](hyp:t): `H_P` as a function of the `τᵢ`. -/
noncomputable def heteroVec (N : U → Finset ι) (pt : ι → κ) (t : U → ℝ) : ℝ :=
  ∑ k, ((1 / ((Fintype.card U : ℝ) - (halo N (part pt k)).card))
      * ∑ i ∈ (halo N (part pt k))ᶜ, t i - (1 / (Fintype.card U : ℝ)) * ∑ i, t i) ^ 2

/-- **The two forms of `H_P`**, for [any unit means](hyp:t): [`∑ₖ (t̄_{−k} − t̄)² = n⁻² ∑ₖ
(∑_{i ∈ D_k} (tᵢ − t̄_{−k}))²`](goal). -/
theorem heteroVec_eq (N : U → Finset ι) (pt : ι → κ) (t : U → ℝ) :
    heteroVec N pt t
      = (1 / (Fintype.card U : ℝ) ^ 2)
        * ∑ k, (∑ i ∈ halo N (part pt k), (t i
          - (1 / ((Fintype.card U : ℝ) - (halo N (part pt k)).card))
            * ∑ i ∈ (halo N (part pt k))ᶜ, t i)) ^ 2 := by
  unfold heteroVec
  conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  set Dk := halo N (part pt k)
  set tb : ℝ := (1 / ((Fintype.card U : ℝ) - Dk.card)) * ∑ i ∈ Dkᶜ, t i with htbdef
  have hc : ∑ i ∈ Dkᶜ, t i = ((Fintype.card U : ℝ) - Dk.card) * tb :=
    sum_compl_eq_mul _ Dk
  have hs : ∑ i, t i = ∑ i ∈ Dk, t i + ∑ i ∈ Dkᶜ, t i :=
    (Finset.sum_add_sum_compl Dk t).symm
  have hd1 : ∑ i ∈ Dk, (t i - tb) = ∑ i ∈ Dk, t i - Dk.card * tb := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hd1, hs, hc]
  rcases eq_or_ne (Fintype.card U : ℝ) 0 with h0 | h0
  · have hd : (Dk.card : ℝ) = 0 := by
      have := Finset.card_le_univ Dk
      have h0' : Fintype.card U = 0 := by exact_mod_cast h0
      simp only [Nat.cast_eq_zero]; omega
    have htb : tb = 0 := by rw [htbdef, h0, hd]; simp
    simp [h0, htb]
  · field_simp
    ring

/-- **Lemma 12, the two forms of `H_P`.** [`∑ₖ (τ̄_{−k} − τ)² = n⁻² ∑ₖ (∑_{i ∈ D_k} (τᵢ −
τ̄_{−k}))²`](goal). -/
theorem heteroP_eq (N : U → Finset ι) (pt : ι → κ) (ψ : U → (∀ i, α i) → ℝ) :
    heteroP D N pt ψ
      = (1 / (Fintype.card U : ℝ) ^ 2)
        * ∑ k, (∑ i ∈ halo N (part pt k), (tauI D ψ i - tauDrop D N pt ψ k)) ^ 2 :=
  heteroVec_eq N pt (tauI D ψ)

end Notation

/-! ### Lemma 12: the bias -/

section Bias

variable (D : ∀ i, FiniteDesign (α i))

omit [Fintype ι] [DecidableEq U] in
lemma mem_halo_iff (N : U → Finset ι) (A : Finset ι) (i : U) :
    i ∈ halo N A ↔ ¬ Disjoint (N i) A := by
  simp [halo]

lemma card_filter_mem_halo (N : U → Finset ι) (pt : ι → κ) (i : U) :
    (Finset.univ.filter (fun k => i ∈ halo N (part pt k))).card = nu N pt i := by
  unfold nu
  congr 1
  exact Finset.filter_congr fun k _ => mem_halo_iff N _ i

/-- [The per-unit weight in the bias bound](goal): `(νᵢ − 1)⁺/n² + ∑_{k : i ∉ D_k} (1/n − 1/(n −
|D_k|))²`. -/
noncomputable def biasCoef (N : U → Finset ι) (pt : ι → κ) (i : U) : ℝ :=
  ((nu N pt i - 1 : ℕ) : ℝ) * (1 / (Fintype.card U : ℝ)) ^ 2
    + ∑ k ∈ Finset.univ.filter (fun k => i ∉ halo N (part pt k)),
        (1 / (Fintype.card U : ℝ) - 1 / ((Fintype.card U : ℝ) - (halo N (part pt k)).card)) ^ 2

lemma biasCoef_nonneg (N : U → Finset ι) (pt : ι → κ) (i : U) : 0 ≤ biasCoef N pt i := by
  unfold biasCoef; positivity

/-- If [`i ∈ D_{k₀}`](hyp:hi), [`∑_{k ≠ k₀} (n⁻¹ b_{ki})² ≤` the per-unit weight](goal). -/
lemma sum_erase_coef_sq_le (N : U → Finset ι) (pt : ι → κ) (i : U) (k₀ : κ)
    (hi : i ∈ halo N (part pt k₀)) :
    ∑ k ∈ Finset.univ.erase k₀, coef N pt k i ^ 2 ≤ biasCoef N pt i := by
  have h1 : ∑ k ∈ Finset.univ.erase k₀, coef N pt k i ^ 2
      = ∑ k ∈ Finset.univ.erase k₀, (if i ∈ halo N (part pt k) then (1 / (Fintype.card U : ℝ)) ^ 2
          else (1 / (Fintype.card U : ℝ)
            - 1 / ((Fintype.card U : ℝ) - (halo N (part pt k)).card)) ^ 2) :=
    Finset.sum_congr rfl fun k _ => by unfold coef; split_ifs <;> rfl
  have hk₀ : k₀ ∈ Finset.univ.filter (fun k => i ∈ halo N (part pt k)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  rw [h1, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.filter_erase,
    Finset.card_erase_of_mem hk₀, card_filter_mem_halo, biasCoef]
  refine add_le_add le_rfl
    (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _)
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ] at hk ⊢
  exact ⟨trivial, hk.2⟩

/-- **The bias, one Hoeffding component at a time.** If [each `ψᵢ` depends only on
`W_{Nᵢ}`](hyp:hψ) and [`B ≠ ∅`](hyp:hB), then [the excess `∑ₖ E((𝒵_k)_B)² − E(τ̂_B)²` lies in `[0,
h_⋆ ∑ᵢ cᵢ E((ψᵢ)_B)²]`](goal), with `cᵢ` the per-unit weight `biasCoef`. -/
theorem perB_bounds (N : U → Finset ι) (pt : ι → κ) (ψ : U → (∀ i, α i) → ℝ)
    (hψ : ∀ i, DependsOn (N i) (ψ i)) (B : Finset ι) (hB : B.Nonempty) :
    0 ≤ ∑ k, (prodDesign D).E (fun w => (∑ i, coef N pt k i * hoeffding D (ψ i) B w) ^ 2)
        - (prodDesign D).E
            (fun w => (∑ i, (1 / (Fintype.card U : ℝ)) * hoeffding D (ψ i) B w) ^ 2)
    ∧ ∑ k, (prodDesign D).E (fun w => (∑ i, coef N pt k i * hoeffding D (ψ i) B w) ^ 2)
        - (prodDesign D).E
            (fun w => (∑ i, (1 / (Fintype.card U : ℝ)) * hoeffding D (ψ i) B w) ^ 2)
      ≤ (hStar N : ℝ)
        * ∑ i, biasCoef N pt i * (prodDesign D).E (fun w => hoeffding D (ψ i) B w ^ 2) := by
  obtain ⟨j, hj⟩ := hB
  set P := prodDesign D
  set x : U → (∀ i, α i) → ℝ := fun i w => hoeffding D (ψ i) B w with hx
  set S := Finset.univ.filter (fun i : U => B ⊆ N i)
  have hzero : ∀ i w, i ∉ S → x i w = 0 := fun i w hi =>
    hoeffding_eq_zero_of_not_subset D (hψ i) (by simpa [S] using hi) w
  have hhalo : S ⊆ halo N {j} := by
    intro i hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [mem_halo_iff]
    exact Finset.not_disjoint_iff.mpr ⟨j, hi hj, Finset.mem_singleton_self j⟩
  have hk0 : ∀ i ∈ S, i ∈ halo N (part pt (pt j)) := by
    intro i hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [mem_halo_iff]
    exact Finset.not_disjoint_iff.mpr ⟨j, hi hj, (mem_part pt _ j).mpr rfl⟩
  have hcardS : (S.card : ℝ) ≤ hStar N := by
    have h2 : (halo N {j}).card ≤ hStar N :=
      Finset.le_sup (f := fun j : ι => (halo N {j}).card) (Finset.mem_univ j)
    exact_mod_cast (Finset.card_le_card hhalo).trans h2
  have hfirst : P.E (fun w => (∑ i, coef N pt (pt j) i * x i w) ^ 2)
      = P.E (fun w => (∑ i, (1 / (Fintype.card U : ℝ)) * x i w) ^ 2) := by
    refine P.E_congr fun w => ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [coef, hk0 i hi]
    · simp [hzero i w hi]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (pt j)), hfirst, add_sub_cancel_left]
  refine ⟨Finset.sum_nonneg fun k _ => P.E_nonneg fun w => sq_nonneg _, ?_⟩
  have hk : ∀ k, P.E (fun w => (∑ i, coef N pt k i * x i w) ^ 2)
      ≤ (hStar N : ℝ) * ∑ i ∈ S, coef N pt k i ^ 2 * P.E (fun w => x i w ^ 2) := by
    intro k
    have hpt : ∀ w, (∑ i, coef N pt k i * x i w) ^ 2
        ≤ (hStar N : ℝ) * ∑ i ∈ S, coef N pt k i ^ 2 * x i w ^ 2 := by
      intro w
      have hres : ∑ i, coef N pt k i * x i w = ∑ i ∈ S, coef N pt k i * x i w :=
        (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by
          rw [hzero i w hi, mul_zero]).symm
      rw [hres]
      calc (∑ i ∈ S, coef N pt k i * x i w) ^ 2
          ≤ (S.card : ℝ) * ∑ i ∈ S, (coef N pt k i * x i w) ^ 2 := sq_sum_le_card_mul_sum_sq
        _ ≤ (hStar N : ℝ) * ∑ i ∈ S, (coef N pt k i * x i w) ^ 2 :=
          mul_le_mul_of_nonneg_right hcardS (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ = (hStar N : ℝ) * ∑ i ∈ S, coef N pt k i ^ 2 * x i w ^ 2 := by simp only [mul_pow]
    calc P.E (fun w => (∑ i, coef N pt k i * x i w) ^ 2)
        ≤ P.E (fun w => (hStar N : ℝ) * ∑ i ∈ S, coef N pt k i ^ 2 * x i w ^ 2) :=
          FiniteDesign.E_mono P hpt
      _ = (hStar N : ℝ) * ∑ i ∈ S, coef N pt k i ^ 2 * P.E (fun w => x i w ^ 2) := by
        rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => FiniteDesign.E_const_mul _ _ _
  have he : ∀ i, 0 ≤ P.E (fun w => x i w ^ 2) := fun i => P.E_nonneg fun w => sq_nonneg _
  calc ∑ k ∈ Finset.univ.erase (pt j), P.E (fun w => (∑ i, coef N pt k i * x i w) ^ 2)
      ≤ ∑ k ∈ Finset.univ.erase (pt j),
          (hStar N : ℝ) * ∑ i ∈ S, coef N pt k i ^ 2 * P.E (fun w => x i w ^ 2) :=
        Finset.sum_le_sum fun k _ => hk k
    _ = (hStar N : ℝ) * ∑ i ∈ S, P.E (fun w => x i w ^ 2)
          * ∑ k ∈ Finset.univ.erase (pt j), coef N pt k i ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    _ ≤ (hStar N : ℝ) * ∑ i ∈ S, P.E (fun w => x i w ^ 2) * biasCoef N pt i :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (sum_erase_coef_sq_le N pt i _ (hk0 i hi)) (he i))
          (Nat.cast_nonneg _)
    _ ≤ (hStar N : ℝ) * ∑ i, biasCoef N pt i * P.E (fun w => x i w ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [Finset.sum_congr rfl fun i _ => mul_comm (P.E (fun w => x i w ^ 2)) (biasCoef N pt i)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          fun i _ _ => mul_nonneg (biasCoef_nonneg N pt i) (he i)

/-- **The excess of `E V̂` over `Var τ̂ + H_P` by Hoeffding component**: [`E V̂ − Var τ̂ − H_P =
∑_{B ≠ ∅} (∑ₖ E((𝒵_k)_B)² − E(τ̂_B)²)`](goal). -/
theorem gap_eq (N : U → Finset ι) (pt : ι → κ) (ψ : U → (∀ i, α i) → ℝ) :
    (prodDesign D).E (vHatParts N pt ψ) - (prodDesign D).Var (tauHat ψ) - heteroP D N pt ψ
      = ∑ B ∈ Finset.univ.filter (fun B : Finset ι => B.Nonempty),
          (∑ k, (prodDesign D).E (fun w => (∑ i, coef N pt k i * hoeffding D (ψ i) B w) ^ 2)
            - (prodDesign D).E
                (fun w => (∑ i, (1 / (Fintype.card U : ℝ)) * hoeffding D (ψ i) B w) ^ 2)) := by
  set P := prodDesign D
  have hV : ∀ k, P.E (fun w => (tauHat ψ w - dropProxy N ψ (part pt k) w) ^ 2)
      = ∑ B ∈ Finset.univ.filter (fun B : Finset ι => B.Nonempty),
          P.E (fun w => (∑ i, coef N pt k i * hoeffding D (ψ i) B w) ^ 2)
        + (tauDrop D N pt ψ k - tauAll D ψ) ^ 2 := by
    intro k
    have h1 := FiniteDesign.Var_eq P (fun w => tauHat ψ w - dropProxy N ψ (part pt k) w)
    rw [E_zPart] at h1
    have h2 : P.Var (fun w => tauHat ψ w - dropProxy N ψ (part pt k) w)
        = ∑ B ∈ Finset.univ.filter (fun B : Finset ι => B.Nonempty),
            P.E (fun w => (∑ i, coef N pt k i * hoeffding D (ψ i) B w) ^ 2) := by
      rw [P.Var_congr (zPart_eq N pt ψ k)]
      exact Var_sum_eq D Finset.univ (coef N pt k) ψ
    rw [h2] at h1
    have : (tauDrop D N pt ψ k - tauAll D ψ) ^ 2 = (tauAll D ψ - tauDrop D N pt ψ k) ^ 2 := by ring
    linarith
  have hT : P.Var (tauHat ψ)
      = ∑ B ∈ Finset.univ.filter (fun B : Finset ι => B.Nonempty),
          P.E (fun w => (∑ i, (1 / (Fintype.card U : ℝ)) * hoeffding D (ψ i) B w) ^ 2) := by
    rw [P.Var_congr (fun w => (show tauHat ψ w = ∑ i, (1 / (Fintype.card U : ℝ)) * ψ i w by
      rw [tauHat, Finset.mul_sum]))]
    exact Var_sum_eq D Finset.univ (fun _ => 1 / (Fintype.card U : ℝ)) ψ
  have hE : P.E (vHatParts N pt ψ)
      = ∑ k, P.E (fun w => (tauHat ψ w - dropProxy N ψ (part pt k) w) ^ 2) :=
    FiniteDesign.E_sum P Finset.univ _
  rw [hE, Finset.sum_congr rfl fun k _ => hV k, Finset.sum_add_distrib, hT,
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ.filter (fun B : Finset ι => B.Nonempty)),
    Finset.sum_sub_distrib, heteroP]
  ring

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (α i)] [Fintype κ] [DecidableEq κ] in
lemma compl_coef_arith (n d : ℝ) (hd0 : 0 ≤ d) (hdn : d ≤ n) :
    (n - d) * (1 / n - 1 / (n - d)) ^ 2 = 1 / n ^ 2 * (d ^ 2 / (n - d)) := by
  rcases eq_or_ne n 0 with hn | hn
  · have : d = 0 := le_antisymm (hn ▸ hdn) hd0
    simp [hn, this]
  rcases eq_or_ne (n - d) 0 with hnd | hnd
  · simp [hnd]
  field_simp
  ring

/-- [`∑ᵢ cᵢ = n⁻² (∑ᵢ (νᵢ − 1)⁺ + ∑ₖ |D_k|²/(n − |D_k|))`](goal). -/
lemma sum_biasCoef (N : U → Finset ι) (pt : ι → κ) :
    ∑ i, biasCoef N pt i
      = 1 / (Fintype.card U : ℝ) ^ 2 * (∑ i, ((nu N pt i - 1 : ℕ) : ℝ)
        + ∑ k, ((halo N (part pt k)).card : ℝ) ^ 2
            / ((Fintype.card U : ℝ) - (halo N (part pt k)).card)) := by
  unfold biasCoef
  rw [Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_comm' (t' := Finset.univ)
      (s' := fun k => Finset.univ.filter (fun i => i ∉ halo N (part pt k)))
      (fun i k => by simp)]
  have hk : ∀ k, ∑ i ∈ Finset.univ.filter (fun i => i ∉ halo N (part pt k)),
      (1 / (Fintype.card U : ℝ) - 1 / ((Fintype.card U : ℝ) - (halo N (part pt k)).card)) ^ 2
      = 1 / (Fintype.card U : ℝ) ^ 2 * (((halo N (part pt k)).card : ℝ) ^ 2
          / ((Fintype.card U : ℝ) - (halo N (part pt k)).card)) := by
    intro k
    have hf : Finset.univ.filter (fun i => i ∉ halo N (part pt k)) = (halo N (part pt k))ᶜ := by
      ext i; simp
    rw [Finset.sum_const, nsmul_eq_mul, hf, Finset.card_compl,
      Nat.cast_sub (Finset.card_le_univ _)]
    exact compl_coef_arith _ _ (Nat.cast_nonneg _) (by exact_mod_cast Finset.card_le_univ _)
  rw [Finset.sum_congr rfl fun k _ => hk k, ← Finset.mul_sum]
  ring

/-- **Lemma 12 (bias_var_delete), bias.** Under [a product design](hyp:D), if [each `ψᵢ` depends
only on `W_{Nᵢ}`](hyp:hψ) and [`|ψᵢ| ≤ C`](hyp:hC), then [`0 ≤ E V̂ − Var τ̂ − H_P ≤ (C² h_⋆/n²)
(∑ᵢ (νᵢ − 1)⁺ + ∑ₖ |D_k|²/(n − |D_k|))`](goal). With `(νᵢ − 1)⁺` this needs no further
hypothesis; `bias_var_delete_bias_paper` is the printed form `∑ᵢ (νᵢ − 1)`, under `Nᵢ ≠ ∅`. -/
theorem bias_var_delete_bias (N : U → Finset ι) (pt : ι → κ) (ψ : U → (∀ i, α i) → ℝ)
    (hψ : ∀ i, DependsOn (N i) (ψ i)) (C : ℝ) (hC : ∀ i w, |ψ i w| ≤ C) :
    0 ≤ (prodDesign D).E (vHatParts N pt ψ) - (prodDesign D).Var (tauHat ψ) - heteroP D N pt ψ
    ∧ (prodDesign D).E (vHatParts N pt ψ) - (prodDesign D).Var (tauHat ψ) - heteroP D N pt ψ
      ≤ C ^ 2 * hStar N / (Fintype.card U : ℝ) ^ 2 * (∑ i, ((nu N pt i - 1 : ℕ) : ℝ)
        + ∑ k, ((halo N (part pt k)).card : ℝ) ^ 2
            / ((Fintype.card U : ℝ) - (halo N (part pt k)).card)) := by
  set P := prodDesign D
  rw [gap_eq]
  refine ⟨Finset.sum_nonneg fun B hB =>
    (perB_bounds D N pt ψ hψ B (Finset.mem_filter.mp hB).2).1, ?_⟩
  calc _ ≤ ∑ B ∈ Finset.univ.filter (fun B : Finset ι => B.Nonempty), (hStar N : ℝ)
          * ∑ i, biasCoef N pt i * P.E (fun w => hoeffding D (ψ i) B w ^ 2) :=
        Finset.sum_le_sum fun B hB => (perB_bounds D N pt ψ hψ B (Finset.mem_filter.mp hB).2).2
    _ = (hStar N : ℝ) * ∑ i, biasCoef N pt i * P.Var (ψ i) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, Var_eq_sum_hoeffding]
    _ ≤ (hStar N : ℝ) * ∑ i, biasCoef N pt i * C ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (Statistics.DesignBased.Var_le_sq_of_abs_le P _ C (hC i))
            (biasCoef_nonneg N pt i))
          (Nat.cast_nonneg _)
    _ = _ := by
        rw [← Finset.sum_mul, sum_biasCoef]
        ring

omit [∀ i, Fintype (α i)] [Fintype U] [DecidableEq U] in
lemma one_le_nu (N : U → Finset ι) (pt : ι → κ) (i : U) (hN : (N i).Nonempty) : 1 ≤ nu N pt i := by
  obtain ⟨j, hj⟩ := hN
  unfold nu
  exact Finset.card_pos.mpr ⟨pt j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.not_disjoint_iff.mpr ⟨j, hj, (mem_part pt _ j).mpr rfl⟩⟩⟩

/-- **Lemma 12 (bias_var_delete), bias, as printed.** Under [a product design](hyp:D), if [each
`ψᵢ` depends only on `W_{Nᵢ}`](hyp:hψ), [`|ψᵢ| ≤ C`](hyp:hC) and [every `Nᵢ` is
nonempty](hyp:hN), then [`0 ≤ E V̂ − Var τ̂ − H_P ≤ (C² h_⋆/n²)(∑ᵢ (νᵢ − 1) + ∑ₖ |D_k|²/(n −
|D_k|))`](goal). The hypothesis `Nᵢ ≠ ∅` is not in the paper; `bias_bound_counterexample` shows
the printed bound fails without it. -/
theorem bias_var_delete_bias_paper (N : U → Finset ι) (pt : ι → κ) (ψ : U → (∀ i, α i) → ℝ)
    (hψ : ∀ i, DependsOn (N i) (ψ i)) (C : ℝ) (hC : ∀ i w, |ψ i w| ≤ C)
    (hN : ∀ i, (N i).Nonempty) :
    0 ≤ (prodDesign D).E (vHatParts N pt ψ) - (prodDesign D).Var (tauHat ψ) - heteroP D N pt ψ
    ∧ (prodDesign D).E (vHatParts N pt ψ) - (prodDesign D).Var (tauHat ψ) - heteroP D N pt ψ
      ≤ C ^ 2 * hStar N / (Fintype.card U : ℝ) ^ 2 * (∑ i, ((nu N pt i : ℝ) - 1)
        + ∑ k, ((halo N (part pt k)).card : ℝ) ^ 2
            / ((Fintype.card U : ℝ) - (halo N (part pt k)).card)) := by
  have h := bias_var_delete_bias D N pt ψ hψ C hC
  have hc : ∀ i, ((nu N pt i - 1 : ℕ) : ℝ) = (nu N pt i : ℝ) - 1 := fun i => by
    rw [Nat.cast_sub (one_le_nu N pt i (hN i)), Nat.cast_one]
  simp only [hc] at h
  exact h

end Bias

/-! ### Lemma 12: the variance -/

section Variance

variable (D : ∀ i, FiniteDesign (α i))

omit [DecidableEq ι] in
/-- **Efron–Stein, pair form.** [`E(f − E[f | W_{−A}])² = ½ E(f(W) − f(W^{(A)}))²`](goal), where
`W^{(A)}` redraws the coordinates in `A` independently. -/
theorem E_sq_sub_intOut_pair [DecidableEq ι] (A : Finset ι) (f : (∀ i, α i) → ℝ) :
    (prodDesign D).E (fun w => (f w - intOut D A f w) ^ 2)
      = (1 / 2) * (prodDesign D).E
          (fun w => (prodDesign D).E (fun v => (f w - f (mergeOn A v w)) ^ 2)) := by
  set P := prodDesign D
  set g := intOut D A f
  have hin : ∀ w, P.E (fun v => (f w - f (mergeOn A v w)) ^ 2)
      = f w ^ 2 + (-2 * f w) * g w + intOut D A (fun u => f u ^ 2) w := by
    intro w
    have : P.E (fun v => (f w - f (mergeOn A v w)) ^ 2)
        = P.E (fun v => (f w ^ 2 + (-2 * f w) * f (mergeOn A v w)) + f (mergeOn A v w) ^ 2) :=
      P.E_congr fun v => by ring
    rw [this, FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_const,
      FiniteDesign.E_const_mul]
    rfl
  have e1 : P.E (fun w => (f w - g w) ^ 2)
      = P.E (fun w => f w ^ 2) + (-2) * P.E (fun w => f w * g w) + P.E (fun w => g w * g w) := by
    have : P.E (fun w => (f w - g w) ^ 2)
        = P.E (fun w => (f w ^ 2 + (-2) * (f w * g w)) + g w * g w) := P.E_congr fun w => by ring
    rw [this, FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_const_mul]
  have e2 : P.E (fun w => P.E (fun v => (f w - f (mergeOn A v w)) ^ 2))
      = P.E (fun w => f w ^ 2) + (-2) * P.E (fun w => f w * g w)
        + P.E (intOut D A (fun u => f u ^ 2)) := by
    have : P.E (fun w => P.E (fun v => (f w - f (mergeOn A v w)) ^ 2))
        = P.E (fun w => (f w ^ 2 + (-2) * (f w * g w)) + intOut D A (fun u => f u ^ 2) w) :=
      P.E_congr fun w => by rw [hin]; ring
    rw [this, FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_const_mul]
  have e3 : P.E (fun w => g w * g w) = P.E (fun w => f w * g w) := by
    have h := E_mul_intOut D A f g
    rw [intOut_of_depOutside D A g (depOutside_intOut D A f)] at h
    rw [h]
    exact P.E_congr fun w => mul_comm _ _
  rw [e1, e2, E_intOut, e3]
  ring

/-- [`ξᵢ = n⁻¹ ∑ₖ b_{ki} 𝒵_k`](goal), the weight of `ψᵢ` in `∂V̂`. -/
noncomputable def xi (N : U → Finset ι) (pt : ι → κ) (ψ : U → (∀ i, α i) → ℝ) (i : U)
    (w : ∀ i, α i) : ℝ :=
  ∑ k, coef N pt k i * (tauHat ψ w - dropProxy N ψ (part pt k) w)

omit [∀ i, Fintype (α i)] in
/-- **One coordinate's effect on `V̂`.** If [each `ψᵢ` depends only on `W_{Nᵢ}`](hyp:hψ), [`|ψᵢ| ≤
C`](hyp:hC) and [`w, w'` differ only at `j`](hyp:hww), then [`(V̂(w) − V̂(w'))² ≤ 8 C² h_⋆
∑_{i ∈ H_{{j}}} (ξᵢ(w)² + ξᵢ(w')²)`](goal). -/
lemma vHat_diff_sq_le (N : U → Finset ι) (pt : ι → κ) (ψ : U → (∀ i, α i) → ℝ)
    (hψ : ∀ i, DependsOn (N i) (ψ i)) (C : ℝ) (hC : ∀ i w, |ψ i w| ≤ C) (j : ι)
    (w w' : ∀ i, α i) (hww : ∀ l, l ≠ j → w l = w' l) :
    (vHatParts N pt ψ w - vHatParts N pt ψ w') ^ 2
      ≤ 8 * C ^ 2 * hStar N * ∑ i ∈ halo N {j}, (xi N pt ψ i w ^ 2 + xi N pt ψ i w' ^ 2) := by
  set H := halo N {j}
  have hloc : ∀ i, i ∉ H → ψ i w = ψ i w' := by
    intro i hi
    rw [mem_halo_iff, not_not] at hi
    exact (dependsOn_iff _ _).mp (hψ i) w w' fun l hl => hww l fun h => by
      subst h; exact Finset.disjoint_singleton_right.mp hi hl
  have hz : ∀ k, (tauHat ψ w - dropProxy N ψ (part pt k) w)
      - (tauHat ψ w' - dropProxy N ψ (part pt k) w')
      = ∑ i, coef N pt k i * (ψ i w - ψ i w') := by
    intro k
    rw [zPart_eq, zPart_eq, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hdiff : vHatParts N pt ψ w - vHatParts N pt ψ w'
      = ∑ i ∈ H, (ψ i w - ψ i w') * (xi N pt ψ i w + xi N pt ψ i w') := by
    unfold vHatParts
    rw [← Finset.sum_sub_distrib]
    calc ∑ k, ((tauHat ψ w - dropProxy N ψ (part pt k) w) ^ 2
          - (tauHat ψ w' - dropProxy N ψ (part pt k) w') ^ 2)
        = ∑ k, ∑ i, coef N pt k i * (ψ i w - ψ i w')
            * ((tauHat ψ w - dropProxy N ψ (part pt k) w)
              + (tauHat ψ w' - dropProxy N ψ (part pt k) w')) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_mul, ← hz k]
          ring
      _ = ∑ i, (ψ i w - ψ i w') * (xi N pt ψ i w + xi N pt ψ i w') := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          unfold xi
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ i ∈ H, (ψ i w - ψ i w') * (xi N pt ψ i w + xi N pt ψ i w') :=
          (Finset.sum_subset (Finset.subset_univ H) fun i _ hi => by
            rw [hloc i hi, sub_self, zero_mul]).symm
  have hH : (H.card : ℝ) ≤ hStar N := by
    exact_mod_cast Finset.le_sup (f := fun j : ι => (halo N {j}).card) (Finset.mem_univ j)
  have hterm : ∀ i, ((ψ i w - ψ i w') * (xi N pt ψ i w + xi N pt ψ i w')) ^ 2
      ≤ 8 * C ^ 2 * (xi N pt ψ i w ^ 2 + xi N pt ψ i w' ^ 2) := by
    intro i
    have h1 := hC i w
    have h2 := hC i w'
    rw [abs_le] at h1 h2
    have hb : (ψ i w - ψ i w') ^ 2 ≤ 4 * C ^ 2 := by nlinarith
    have hx : (xi N pt ψ i w + xi N pt ψ i w') ^ 2
        ≤ 2 * (xi N pt ψ i w ^ 2 + xi N pt ψ i w' ^ 2) := by
      nlinarith [sq_nonneg (xi N pt ψ i w - xi N pt ψ i w')]
    rw [mul_pow]
    calc (ψ i w - ψ i w') ^ 2 * (xi N pt ψ i w + xi N pt ψ i w') ^ 2
        ≤ (4 * C ^ 2) * (2 * (xi N pt ψ i w ^ 2 + xi N pt ψ i w' ^ 2)) :=
          mul_le_mul hb hx (sq_nonneg _) (by positivity)
      _ = 8 * C ^ 2 * (xi N pt ψ i w ^ 2 + xi N pt ψ i w' ^ 2) := by ring
  rw [hdiff]
  calc (∑ i ∈ H, (ψ i w - ψ i w') * (xi N pt ψ i w + xi N pt ψ i w')) ^ 2
      ≤ (H.card : ℝ) * ∑ i ∈ H, ((ψ i w - ψ i w') * (xi N pt ψ i w + xi N pt ψ i w')) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ (hStar N : ℝ) * ∑ i ∈ H, 8 * C ^ 2 * (xi N pt ψ i w ^ 2 + xi N pt ψ i w' ^ 2) :=
        mul_le_mul hH (Finset.sum_le_sum fun i _ => hterm i)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    _ = 8 * C ^ 2 * hStar N * ∑ i ∈ H, (xi N pt ψ i w ^ 2 + xi N pt ψ i w' ^ 2) := by
        rw [← Finset.mul_sum]; ring

/-- **The Efron–Stein term of one coordinate.** Under the hypotheses of `vHat_diff_sq_le`,
[`E(V̂ − E[V̂ | W_{−j}])² ≤ 8 C² h_⋆ ∑_{i ∈ H_{{j}}} E ξᵢ²`](goal). -/
lemma E_sq_sub_intOut_vHat_le (N : U → Finset ι) (pt : ι → κ) (ψ : U → (∀ i, α i) → ℝ)
    (hψ : ∀ i, DependsOn (N i) (ψ i)) (C : ℝ) (hC : ∀ i w, |ψ i w| ≤ C) (j : ι) :
    (prodDesign D).E (fun w => (vHatParts N pt ψ w - intOut D {j} (vHatParts N pt ψ) w) ^ 2)
      ≤ 8 * C ^ 2 * hStar N
        * ∑ i ∈ halo N {j}, (prodDesign D).E (fun w => xi N pt ψ i w ^ 2) := by
  set P := prodDesign D
  set c := 8 * C ^ 2 * (hStar N : ℝ)
  set g : U → (∀ i, α i) → ℝ := fun i w => xi N pt ψ i w ^ 2
  rw [E_sq_sub_intOut_pair]
  have hpt : ∀ w v, (vHatParts N pt ψ w - vHatParts N pt ψ (mergeOn {j} v w)) ^ 2
      ≤ c * ∑ i ∈ halo N {j}, (g i w + g i (mergeOn {j} v w)) := fun w v =>
    vHat_diff_sq_le N pt ψ hψ C hC j w _ fun l hl =>
      (mergeOn_eq_outside {j} v w l (Finset.notMem_singleton.mpr hl)).symm
  have hin : ∀ w, P.E (fun v => c * ∑ i ∈ halo N {j}, (g i w + g i (mergeOn {j} v w)))
      = c * ∑ i ∈ halo N {j}, (g i w + intOut D {j} (g i) w) := by
    intro w
    rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [FiniteDesign.E_add, FiniteDesign.E_const]; rfl
  have hout : P.E (fun w => c * ∑ i ∈ halo N {j}, (g i w + intOut D {j} (g i) w))
      = c * ∑ i ∈ halo N {j}, (P.E (g i) + P.E (g i)) := by
    rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [FiniteDesign.E_add, E_intOut]
  calc 1 / 2 * P.E (fun w => P.E (fun v =>
        (vHatParts N pt ψ w - vHatParts N pt ψ (mergeOn {j} v w)) ^ 2))
      ≤ 1 / 2 * P.E (fun w => P.E (fun v =>
          c * ∑ i ∈ halo N {j}, (g i w + g i (mergeOn {j} v w)))) :=
        mul_le_mul_of_nonneg_left
          (FiniteDesign.E_mono P fun w => FiniteDesign.E_mono P fun v => hpt w v) (by norm_num)
    _ = c * ∑ i ∈ halo N {j}, P.E (g i) := by
        rw [P.E_congr hin, hout, Finset.sum_add_distrib]
        ring

omit [∀ i, Fintype (α i)] in
/-- **The `ξ`, `ζ` step.** If [`|D_k| < n` for every part](hyp:hd), then [`∑ᵢ ξᵢ² ≤ ν_⋆ d_⋆ /
(n − d_⋆)² · V̂`](goal) pointwise. -/
lemma sum_xi_sq_le (N : U → Finset ι) (pt : ι → κ) (ψ : U → (∀ i, α i) → ℝ)
    (hd : ∀ k, (halo N (part pt k)).card < Fintype.card U) (w : ∀ i, α i) :
    ∑ i, xi N pt ψ i w ^ 2
      ≤ (nuStar N pt : ℝ) * dStar N pt / ((Fintype.card U : ℝ) - dStar N pt) ^ 2
        * vHatParts N pt ψ w := by
  set n : ℝ := (Fintype.card U : ℝ)
  set d : κ → ℝ := fun k => ((halo N (part pt k)).card : ℝ)
  set Z : κ → ℝ := fun k => tauHat ψ w - dropProxy N ψ (part pt k) w
  set K : U → Finset κ := fun i => Finset.univ.filter (fun k => i ∈ halo N (part pt k))
  set ζ : U → ℝ := fun i => ∑ k ∈ K i, Z k / (n - d k)
  set m : ℝ := 1 / n * ∑ i, ζ i
  have hnk : ∀ k, 0 < n - d k := fun k => by
    have := hd k; simp only [n, d]; rw [sub_pos]; exact_mod_cast this
  have hn : ∀ k : κ, 0 < n := fun k => by
    have := hd k; simp only [n]; exact_mod_cast (Nat.zero_le _).trans_lt this
  have hζ : ∀ i, ζ i = ∑ k, if i ∈ halo N (part pt k) then Z k / (n - d k) else 0 :=
    fun i => Finset.sum_filter _ _
  have hsumζ : ∑ i, ζ i = ∑ k, d k * (Z k / (n - d k)) := by
    simp_rw [hζ]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul]
  have hξ : ∀ i, xi N pt ψ i w = ζ i - m := by
    intro i
    simp only [m]
    rw [hsumζ, hζ, Finset.mul_sum, ← Finset.sum_sub_distrib]
    unfold xi
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 := (hnk k).ne'
    have h2 := (hn k).ne'
    simp only [coef, Z, n, d] at h1 h2 ⊢
    split_ifs
    · field_simp
    · field_simp; ring
  have hmean : ∑ i, xi N pt ψ i w ^ 2 ≤ ∑ i, ζ i ^ 2 := by
    simp_rw [hξ]
    rcases eq_or_ne n 0 with h0 | h0
    · have : (Finset.univ : Finset U) = ∅ := by
        rw [Finset.univ_eq_empty_iff, ← Fintype.card_eq_zero_iff]
        simp only [n] at h0; exact_mod_cast h0
      simp [this]
    have hs : ∑ i, ζ i = n * m := by simp only [m]; field_simp
    have : ∑ i, (ζ i - m) ^ 2 = ∑ i, ζ i ^ 2 + (-2 * m) * ∑ i, ζ i + n * m ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      have hc : n * m ^ 2 = ∑ _i : U, m ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      rw [hc, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hs]
    nlinarith [sq_nonneg m, (show (0 : ℝ) ≤ n by positivity)]
  have hνK : ∀ i, ((K i).card : ℝ) ≤ nuStar N pt := fun i => by
    have : (K i).card = nu N pt i := card_filter_mem_halo N pt i
    rw [this]
    exact_mod_cast Finset.le_sup (f := fun i : U => nu N pt i) (Finset.mem_univ i)
  have hζsq : ∀ i, ζ i ^ 2 ≤ (nuStar N pt : ℝ) * ∑ k ∈ K i, (Z k / (n - d k)) ^ 2 := fun i =>
    sq_sum_le_card_mul_sum_sq.trans
      (mul_le_mul_of_nonneg_right (hνK i) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hswap : ∑ i, ∑ k ∈ K i, (Z k / (n - d k)) ^ 2 = ∑ k, d k * (Z k / (n - d k)) ^ 2 := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun k => halo N (part pt k))
      (fun i k => by simp [K])]
    exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_const, nsmul_eq_mul]
  have hratio : ∀ k, d k / (n - d k) ^ 2
      ≤ (dStar N pt : ℝ) / ((Fintype.card U : ℝ) - dStar N pt) ^ 2 := by
    intro k
    have hdk : d k ≤ dStar N pt := by
      have := Finset.le_sup (f := fun k : κ => (halo N (part pt k)).card) (Finset.mem_univ k)
      simp only [d]; exact_mod_cast (this : _ ≤ dStar N pt)
    have hds : (dStar N pt : ℝ) < n := by
      have hU : 0 < Fintype.card U := (Nat.zero_le _).trans_lt (hd k)
      have : dStar N pt < Fintype.card U :=
        (Finset.sup_lt_iff (by simpa using hU)).mpr fun k _ => hd k
      simp only [n]; exact_mod_cast this
    exact div_le_div₀ (Nat.cast_nonneg _) hdk (by nlinarith)
      (pow_le_pow_left₀ (by linarith) (by linarith) 2)
  calc ∑ i, xi N pt ψ i w ^ 2 ≤ ∑ i, ζ i ^ 2 := hmean
    _ ≤ ∑ i, (nuStar N pt : ℝ) * ∑ k ∈ K i, (Z k / (n - d k)) ^ 2 := Finset.sum_le_sum fun i _ =>
      hζsq i
    _ = (nuStar N pt : ℝ) * ∑ k, d k / (n - d k) ^ 2 * Z k ^ 2 := by
        rw [← Finset.mul_sum, hswap]
        congr 1
        exact Finset.sum_congr rfl fun k _ => by rw [div_pow]; ring
    _ ≤ (nuStar N pt : ℝ) * ∑ k, (dStar N pt : ℝ) / ((Fintype.card U : ℝ) - dStar N pt) ^ 2
          * Z k ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_right (hratio k) (sq_nonneg _)) (Nat.cast_nonneg _)
    _ = _ := by
        rw [← Finset.mul_sum]
        unfold vHatParts
        ring

/-- **Lemma 12 (bias_var_delete), variance.** Under [a product design](hyp:D), if [each `ψᵢ`
depends only on `W_{Nᵢ}`](hyp:hψ), [`|ψᵢ| ≤ C`](hyp:hC) and [`|D_k| < n` for every part](hyp:hd),
then [`Var V̂ ≤ 8 C² h_⋆ · N_⋆ ν_⋆ d_⋆ / (n − d_⋆)² · E V̂`](goal). The hypothesis `|D_k| < n`
is implicit in the paper, whose proxy divides by `n − |D_k|`. -/
theorem bias_var_delete_var (N : U → Finset ι) (pt : ι → κ) (ψ : U → (∀ i, α i) → ℝ)
    (hψ : ∀ i, DependsOn (N i) (ψ i)) (C : ℝ) (hC : ∀ i w, |ψ i w| ≤ C)
    (hd : ∀ k, (halo N (part pt k)).card < Fintype.card U) :
    (prodDesign D).Var (vHatParts N pt ψ)
      ≤ 8 * C ^ 2 * hStar N * ((NStar N : ℝ) * nuStar N pt * dStar N pt
          / ((Fintype.card U : ℝ) - dStar N pt) ^ 2) * (prodDesign D).E (vHatParts N pt ψ) := by
  set P := prodDesign D
  set c := 8 * C ^ 2 * (hStar N : ℝ)
  have hc : 0 ≤ c := by positivity
  have he : ∀ i, 0 ≤ P.E (fun w => xi N pt ψ i w ^ 2) := fun i => P.E_nonneg fun _ => sq_nonneg _
  have hswap : ∑ j, ∑ i ∈ halo N {j}, P.E (fun w => xi N pt ψ i w ^ 2)
      = ∑ i, ((N i).card : ℝ) * P.E (fun w => xi N pt ψ i w ^ 2) := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun i => N i) (fun j i => by
      simp [mem_halo_iff, Finset.disjoint_singleton_right])]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_const, nsmul_eq_mul]
  have hNi : ∀ i, ((N i).card : ℝ) ≤ NStar N := fun i => by
    exact_mod_cast Finset.le_sup (f := fun i : U => (N i).card) (Finset.mem_univ i)
  calc P.Var (vHatParts N pt ψ)
      ≤ ∑ j, P.E (fun w => (vHatParts N pt ψ w - intOut D {j} (vHatParts N pt ψ) w) ^ 2) :=
        efronStein D _
    _ ≤ ∑ j, c * ∑ i ∈ halo N {j}, P.E (fun w => xi N pt ψ i w ^ 2) :=
        Finset.sum_le_sum fun j _ => E_sq_sub_intOut_vHat_le D N pt ψ hψ C hC j
    _ = c * ∑ i, ((N i).card : ℝ) * P.E (fun w => xi N pt ψ i w ^ 2) := by
        rw [← Finset.mul_sum, hswap]
    _ ≤ c * ∑ i, (NStar N : ℝ) * P.E (fun w => xi N pt ψ i w ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (hNi i) (he i)) hc
    _ = c * NStar N * P.E (fun w => ∑ i, xi N pt ψ i w ^ 2) := by
        rw [← Finset.mul_sum, FiniteDesign.E_sum]; ring
    _ ≤ c * NStar N * P.E (fun w => (nuStar N pt : ℝ) * dStar N pt
          / ((Fintype.card U : ℝ) - dStar N pt) ^ 2 * vHatParts N pt ψ w) :=
        mul_le_mul_of_nonneg_left (FiniteDesign.E_mono P fun w => sum_xi_sq_le N pt ψ hd w)
          (by positivity)
    _ = _ := by
        rw [FiniteDesign.E_const_mul]
        ring

end Variance

/-! ### Corollary 13 -/

section Corollary

omit [Fintype U] [DecidableEq U] in
/-- [`νᵢ ≤ |Nᵢ|`](goal): each part meeting `Nᵢ` contains a coordinate of `Nᵢ`. -/
lemma nu_le_card (N : U → Finset ι) (pt : ι → κ) (i : U) : nu N pt i ≤ (N i).card := by
  unfold nu
  calc (Finset.univ.filter (fun k => ¬ Disjoint (N i) (part pt k))).card
      ≤ ((N i).image pt).card := Finset.card_le_card fun k hk => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        obtain ⟨j, hj, hjk⟩ := Finset.not_disjoint_iff.mp hk
        exact Finset.mem_image.mpr ⟨j, hj, (mem_part pt k j).mp hjk⟩
    _ ≤ (N i).card := Finset.card_image_le

omit [DecidableEq U] in
/-- [`ν_⋆ ≤ N_⋆`](goal). -/
lemma nuStar_le_NStar (N : U → Finset ι) (pt : ι → κ) : nuStar N pt ≤ NStar N :=
  Finset.sup_le fun i _ => (nu_le_card N pt i).trans
    (Finset.le_sup (f := fun i : U => (N i).card) (Finset.mem_univ i))

/-- [The boundary `∂_P = {i : νᵢ ≥ 2}`](goal) of [a partition](hyp:pt). -/
def boundary (N : U → Finset ι) (pt : ι → κ) : Finset U :=
  Finset.univ.filter (fun i => 2 ≤ nu N pt i)

omit [DecidableEq U] in
/-- [`∑ᵢ (νᵢ − 1)⁺ ≤ ν_⋆ |∂_P|`](goal). -/
lemma sum_nu_sub_one_le (N : U → Finset ι) (pt : ι → κ) :
    ∑ i, (nu N pt i - 1) ≤ nuStar N pt * (boundary N pt).card := by
  rw [← Finset.sum_filter_of_ne (p := fun i => 2 ≤ nu N pt i) fun i _ h => by omega]
  calc ∑ i ∈ boundary N pt, (nu N pt i - 1) ≤ ∑ _i ∈ boundary N pt, nuStar N pt :=
        Finset.sum_le_sum fun i _ => (Nat.sub_le _ _).trans
          (Finset.le_sup (f := fun i : U => nu N pt i) (Finset.mem_univ i))
    _ = nuStar N pt * (boundary N pt).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

omit [DecidableEq U] in
/-- **The arithmetic of Corollary 13.** Given the two bounds of Lemma 12 on [the excess
`gap`](hyp:hup) and on [the variance `VV`](hyp:hv) of an estimator with [mean `EV ≥ 0`](hyp:hEV),
the conditions of Corollary 13 give [its two bounds](goal). -/
lemma bounded_deg_arith [Nonempty U] (N : U → Finset ι) (pt : ι → κ) (C : ℝ) {gap VV EV : ℝ}
    (hEV : 0 ≤ EV)
    (hup : gap ≤ C ^ 2 * hStar N / (Fintype.card U : ℝ) ^ 2 * (∑ i, ((nu N pt i - 1 : ℕ) : ℝ)
        + ∑ k, ((halo N (part pt k)).card : ℝ) ^ 2
            / ((Fintype.card U : ℝ) - (halo N (part pt k)).card)))
    (hv : (∀ k, (halo N (part pt k)).card < Fintype.card U) →
      VV ≤ 8 * C ^ 2 * hStar N * ((NStar N : ℝ) * nuStar N pt * dStar N pt
          / ((Fintype.card U : ℝ) - dStar N pt) ^ 2) * EV)
    (b c₁ c₂ : ℝ) (hc₂ : 0 < c₂) (hN : (NStar N : ℝ) ≤ b)
    (hh : (hStar N : ℝ) ≤ b)
    (hd : (dStar N pt : ℝ) ≤ c₁ * Fintype.card U / Fintype.card κ)
    (hnd : c₂ * Fintype.card U ≤ (Fintype.card U : ℝ) - dStar N pt) :
    gap ≤ C ^ 2 * b ^ 2 * (boundary N pt).card / (Fintype.card U : ℝ) ^ 2
        + C ^ 2 * b * c₁ ^ 2 / c₂ / ((Fintype.card U : ℝ) * Fintype.card κ)
    ∧ VV ≤ 8 * C ^ 2 * b ^ 3 * c₁ / c₂ ^ 2 * EV
          / ((Fintype.card U : ℝ) * Fintype.card κ) := by
  set n : ℝ := (Fintype.card U : ℝ) with hn_def
  set K : ℝ := (Fintype.card κ : ℝ) with hK_def
  set ds : ℝ := (dStar N pt : ℝ)
  have hn : 0 < n := by simp only [n]; exact_mod_cast Fintype.card_pos
  have hds0 : 0 ≤ ds := Nat.cast_nonneg _
  have hnds : 0 < n - ds := lt_of_lt_of_le (mul_pos hc₂ hn) hnd
  have hb : 0 ≤ b := (Nat.cast_nonneg _).trans hh
  have hdk : ∀ k, ((halo N (part pt k)).card : ℝ) ≤ ds := fun k => by
    have := Finset.le_sup (f := fun k : κ => (halo N (part pt k)).card) (Finset.mem_univ k)
    simp only [ds]; exact_mod_cast (this : _ ≤ dStar N pt)
  have hlt : ∀ k, (halo N (part pt k)).card < Fintype.card U := fun k => by
    have : ((halo N (part pt k)).card : ℝ) < n := by linarith [hdk k]
    simp only [n] at this; exact_mod_cast this
  have hν : (nuStar N pt : ℝ) ≤ b :=
    (by exact_mod_cast nuStar_le_NStar N pt : (nuStar N pt : ℝ) ≤ NStar N).trans hN
  have hc1 : 0 ≤ c₁ * n / K := hds0.trans hd
  refine ⟨?_, ?_⟩
  · -- the bias
    set S1 : ℝ := ∑ i, ((nu N pt i - 1 : ℕ) : ℝ)
    set S2 : ℝ := ∑ k, ((halo N (part pt k)).card : ℝ) ^ 2 / (n - (halo N (part pt k)).card)
    have hS1 : S1 ≤ b * (boundary N pt).card := by
      have h := sum_nu_sub_one_le N pt
      have h' : S1 ≤ (nuStar N pt : ℝ) * (boundary N pt).card := by
        simp only [S1]; exact_mod_cast h
      exact h'.trans (mul_le_mul_of_nonneg_right hν (Nat.cast_nonneg _))
    have hS1n : 0 ≤ S1 := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hS2n : 0 ≤ S2 := Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _)
      (by linarith [hdk k])
    have hS2 : S2 ≤ c₁ ^ 2 * n / (c₂ * K) := by
      have hper : ∀ k, ((halo N (part pt k)).card : ℝ) ^ 2 / (n - (halo N (part pt k)).card)
          ≤ (c₁ * n / K) ^ 2 / (c₂ * n) := fun k =>
        div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (Nat.cast_nonneg _) ((hdk k).trans hd) 2)
          (mul_pos hc₂ hn) (hnd.trans (by linarith [hdk k]))
      calc S2 ≤ ∑ _k : κ, (c₁ * n / K) ^ 2 / (c₂ * n) := Finset.sum_le_sum fun k _ => hper k
        _ = K * ((c₁ * n / K) ^ 2 / (c₂ * n)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        _ = c₁ ^ 2 * n / (c₂ * K) := by
          rcases eq_or_ne K 0 with hK | hK
          · simp [hK]
          · field_simp
    calc _ ≤ C ^ 2 * hStar N / n ^ 2 * (S1 + S2) := hup
      _ ≤ C ^ 2 * b / n ^ 2 * (b * (boundary N pt).card + c₁ ^ 2 * n / (c₂ * K)) :=
          mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
            (sq_nonneg _)) (add_le_add hS1 hS2) (add_nonneg hS1n hS2n) (by positivity)
      _ = _ := by
          rcases eq_or_ne K 0 with hK | hK
          · simp [hK]; ring
          · field_simp
  · -- the variance
    have hv := hv hlt
    have hfac : (hStar N : ℝ) * ((NStar N : ℝ) * nuStar N pt * ds / (n - ds) ^ 2)
        ≤ b * (b * b * (c₁ * n / K) / (c₂ * n) ^ 2) := by
      refine mul_le_mul hh (div_le_div₀ (mul_nonneg (mul_nonneg hb hb) hc1) ?_ (by positivity)
        (pow_le_pow_left₀ (mul_pos hc₂ hn).le hnd 2)) (by positivity) hb
      exact mul_le_mul (mul_le_mul hN hν (Nat.cast_nonneg _) hb) hd hds0 (by positivity)
    calc _ ≤ 8 * C ^ 2 * hStar N * ((NStar N : ℝ) * nuStar N pt * ds / (n - ds) ^ 2)
          * EV := hv
      _ ≤ 8 * C ^ 2 * (b * (b * b * (c₁ * n / K) / (c₂ * n) ^ 2))
          * EV := by
          rw [mul_assoc (8 * C ^ 2)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (by positivity)) hEV
      _ = _ := by
          rcases eq_or_ne K 0 with hK | hK
          · simp [hK]
          · field_simp

/-- **Corollary 13 (bounded_deg_bv), explicit constants.** Under [a product design](hyp:D), if
[each `ψᵢ` depends only on `W_{Nᵢ}`](hyp:hψ), [`|ψᵢ| ≤ C`](hyp:hC), [`N_⋆ ≤ b`](hyp:hN), [`h_⋆ ≤
b`](hyp:hh), [`d_⋆ ≤ c₁ n/K`](hyp:hd) and [`n − d_⋆ ≥ c₂ n` with `c₂ > 0`](hyp:hnd), then [`0 ≤
E V̂ − Var τ̂ − H_P ≤ C² b² |∂_P|/n² + (C² b c₁²/c₂)/(nK)` and `Var V̂ ≤ (8 C² b³ c₁/c₂²) E
V̂/(nK)`](goal). -/
theorem bounded_deg_bv [Nonempty U] (D : ∀ i, FiniteDesign (α i)) (N : U → Finset ι)
    (pt : ι → κ) (ψ : U → (∀ i, α i) → ℝ) (hψ : ∀ i, DependsOn (N i) (ψ i)) (C : ℝ)
    (hC : ∀ i w, |ψ i w| ≤ C) (b c₁ c₂ : ℝ) (hc₂ : 0 < c₂) (hN : (NStar N : ℝ) ≤ b)
    (hh : (hStar N : ℝ) ≤ b)
    (hd : (dStar N pt : ℝ) ≤ c₁ * Fintype.card U / Fintype.card κ)
    (hnd : c₂ * Fintype.card U ≤ (Fintype.card U : ℝ) - dStar N pt) :
    0 ≤ (prodDesign D).E (vHatParts N pt ψ) - (prodDesign D).Var (tauHat ψ) - heteroP D N pt ψ
    ∧ (prodDesign D).E (vHatParts N pt ψ) - (prodDesign D).Var (tauHat ψ) - heteroP D N pt ψ
      ≤ C ^ 2 * b ^ 2 * (boundary N pt).card / (Fintype.card U : ℝ) ^ 2
        + C ^ 2 * b * c₁ ^ 2 / c₂ / ((Fintype.card U : ℝ) * Fintype.card κ)
    ∧ (prodDesign D).Var (vHatParts N pt ψ)
      ≤ 8 * C ^ 2 * b ^ 3 * c₁ / c₂ ^ 2 * (prodDesign D).E (vHatParts N pt ψ)
          / ((Fintype.card U : ℝ) * Fintype.card κ) := by
  obtain ⟨hlo, hup⟩ := bias_var_delete_bias D N pt ψ hψ C hC
  exact ⟨hlo, bounded_deg_arith N pt C ((prodDesign D).E_nonneg fun w =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _) hup (bias_var_delete_var D N pt ψ hψ C hC)
    b c₁ c₂ hc₂ hN hh hd hnd⟩

end Corollary

/-! ### Corollary 13: the graph setting -/

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- [The ball `B₂(i)` of radius two](goal) in [a graph](hyp:G). -/
def ball2 (i : V) : Finset V :=
  insert i (G.neighborFinset i ∪ (G.neighborFinset i).biUnion (fun v => G.neighborFinset v))

lemma mem_ball2 (i l : V) : l ∈ ball2 G i ↔ l = i ∨ G.Adj i l ∨ ∃ m, G.Adj i m ∧ G.Adj m l := by
  simp [ball2, SimpleGraph.mem_neighborFinset]

lemma mem_ball2_comm (i l : V) : l ∈ ball2 G i ↔ i ∈ ball2 G l := by
  rw [mem_ball2, mem_ball2]
  constructor
  · rintro (h | h | ⟨m, h1, h2⟩)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr ⟨m, h2.symm, h1.symm⟩)
  · rintro (h | h | ⟨m, h1, h2⟩)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr ⟨m, h2.symm, h1.symm⟩)

/-- If [every degree is at most `Δ`](hyp:hΔ), then [`|B₂(i)| ≤ 1 + Δ + Δ²`](goal). -/
lemma card_ball2_le (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ) (i : V) :
    (ball2 G i).card ≤ 1 + Δ + Δ ^ 2 := by
  unfold ball2
  have h1 : (G.neighborFinset i).card ≤ Δ := hΔ i
  have h2 : ((G.neighborFinset i).biUnion (fun v => G.neighborFinset v)).card ≤ Δ * Δ :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun v _ => hΔ v).trans
      (by rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul h1 le_rfl))
  calc _ ≤ (G.neighborFinset i ∪ (G.neighborFinset i).biUnion (fun v => G.neighborFinset v)).card
         + 1 :=
        Finset.card_insert_le _ _
    _ ≤ (Δ + Δ * Δ) + 1 := by
        have := Finset.card_union_le (G.neighborFinset i)
          ((G.neighborFinset i).biUnion (fun v => G.neighborFinset v))
        omega
    _ = 1 + Δ + Δ ^ 2 := by ring

/-- **Corollary 13, the graph bounds.** If [`Nᵢ ⊆ B₂(i)`](hyp:hN) in [a graph of maximum degree
`Δ`](hyp:hΔ) on the units (`U = ι`), then [`N_⋆ ≤ 1 + Δ + Δ²` and `h_⋆ ≤ 1 + Δ + Δ²`](goal). -/
theorem NStar_hStar_le_ball2 (N : V → Finset V) (hN : ∀ i, N i ⊆ ball2 G i) (Δ : ℕ)
    (hΔ : ∀ v, G.degree v ≤ Δ) : NStar N ≤ 1 + Δ + Δ ^ 2 ∧ hStar N ≤ 1 + Δ + Δ ^ 2 := by
  refine ⟨Finset.sup_le fun i _ => (Finset.card_le_card (hN i)).trans (card_ball2_le G Δ hΔ i),
    Finset.sup_le fun j _ => ?_⟩
  refine (Finset.card_le_card fun i hi => ?_).trans (card_ball2_le G Δ hΔ j)
  rw [mem_halo_iff, Finset.disjoint_singleton_right, not_not] at hi
  exact (mem_ball2_comm G j i).mpr (hN i hi)

end Graph

/-! ### Lemma 12: the printed bias bound needs `Nᵢ ≠ ∅` -/

section Counterexample

/-- A fair coin. -/
noncomputable def cxD : ∀ _ : Fin 2, FiniteDesign Bool := fun _ =>
  ⟨fun _ => 1 / 2, fun _ => by norm_num, by simp⟩

/-- Exposure sets `N₀ = {0}`, `N₁ = {1}`, `N₂ = ∅`. -/
def cxN : Fin 3 → Finset (Fin 2) := ![{0}, {1}, ∅]

/-- A Rademacher sign. -/
def cxs (b : Bool) : ℝ := if b then 1 else -1

/-- `ψ₀ = ε₀`, `ψ₁ = ε₁`, `ψ₂ = 0`. -/
noncomputable def cxψ : Fin 3 → (Fin 2 → Bool) → ℝ :=
    ![fun w => cxs (w 0), fun w => cxs (w 1), fun _ => 0]

lemma cx_E (X : (Fin 2 → Bool) → ℝ) :
    (prodDesign cxD).E X
      = (1 / 4) * (X ![true, true] + X ![true, false] + X ![false, true] + X ![false, false]) := by
  unfold FiniteDesign.E
  rw [← (piFinTwoEquiv fun _ => Bool).symm.sum_comp]
  simp [Fintype.sum_prod_type, cxD, piFinTwoEquiv]
  have e : ∀ a b : Bool, (Fin.cons a (Fin.cons b finZeroElim : Fin 1 → Bool) : Fin 2 → Bool)
    = ![a, b] :=
    fun a b => funext fun i => by fin_cases i <;> rfl
  simp only [e]
  ring

lemma cx_halo0 : halo cxN (part id (0 : Fin 2)) = {0} := by decide
lemma cx_halo1 : halo cxN (part id (1 : Fin 2)) = {1} := by decide

/-- **Counterexample to the printed bias bound of Lemma 12.** With [two fair coins `ε₀, ε₁`, parts
`V_k = {k}`, `ψ₀ = ε₀`, `ψ₁ = ε₁` and `ψ₂ = 0` with `N₂ = ∅`](hyp:cxN), every hypothesis of
Lemma 12 holds with `C = 1`, but [`E V̂ − Var τ̂ − H_P = 1/18` while the printed bound
`(C² h_⋆/n²)(∑ᵢ (νᵢ − 1) + ∑ₖ |D_k|²/(n − |D_k|))` is `0`](goal): the unit with `N₂ = ∅` adds
`ν₂ − 1 = −1`. -/
theorem bias_bound_counterexample :
    (∀ i, DependsOn (cxN i) (cxψ i)) ∧ (∀ i w, |cxψ i w| ≤ 1)
    ∧ (prodDesign cxD).E (vHatParts cxN id cxψ) - (prodDesign cxD).Var (tauHat cxψ)
        - heteroP cxD cxN id cxψ = 1 / 18
    ∧ (1 : ℝ) ^ 2 * hStar cxN / (Fintype.card (Fin 3) : ℝ) ^ 2
        * (∑ i, ((nu cxN id i : ℝ) - 1)
          + ∑ k, ((halo cxN (part id k)).card : ℝ) ^ 2
              / ((Fintype.card (Fin 3) : ℝ) - (halo cxN (part id k)).card)) = 0 := by
  have hs : ∀ b, |cxs b| ≤ 1 := fun b => by cases b <;> simp [cxs]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    rw [dependsOn_iff]
    intro w w' h
    fin_cases i
    · simp [cxψ, cxN] at h ⊢; rw [h]
    · simp [cxψ, cxN] at h ⊢; rw [h]
    · simp [cxψ]
  · intro i w
    fin_cases i <;> simp [cxψ, hs]
  · have hdrop0 : ∀ w, dropProxy cxN cxψ (part id (0 : Fin 2)) w = cxs (w 1) / 2 := by
      intro w
      rw [dropProxy, cx_halo0, show ({0} : Finset (Fin 3))ᶜ = {1, 2} by decide]
      simp [cxψ]; ring
    have hdrop1 : ∀ w, dropProxy cxN cxψ (part id (1 : Fin 2)) w = cxs (w 0) / 2 := by
      intro w
      rw [dropProxy, cx_halo1, show ({1} : Finset (Fin 3))ᶜ = {0, 2} by decide]
      simp [cxψ]; ring
    have htau : ∀ w, tauHat cxψ w = (cxs (w 0) + cxs (w 1)) / 3 := by
      intro w
      simp [tauHat, Fin.sum_univ_three, cxψ]; ring
    have hV : ∀ w, vHatParts cxN id cxψ w
        = ((cxs (w 0) + cxs (w 1)) / 3 - cxs (w 1) / 2) ^ 2
          + ((cxs (w 0) + cxs (w 1)) / 3 - cxs (w 0) / 2) ^ 2 := by
      intro w
      simp only [vHatParts, Fin.sum_univ_two, htau]
      rw [hdrop0, hdrop1]
    have hτi : ∀ i, tauI cxD cxψ i = 0 := by
      intro i
      fin_cases i <;> simp [tauI, cx_E, cxψ, cxs]
    have hH : heteroP cxD cxN id cxψ = 0 := by
      simp [heteroP, tauDrop, tauAll, hτi]
    rw [hH, FiniteDesign.Var, cx_E, cx_E, cx_E]
    simp only [hV, htau]
    simp [cxs]
    norm_num
  · have hh : hStar cxN = 1 := by decide
    have hn : ∀ i, nu cxN id i = if i = 2 then 0 else 1 := by decide
    simp [hh, hn, Fin.sum_univ_three, Fin.sum_univ_two, cx_halo0, cx_halo1]
    norm_num

end Counterexample

end NeymanJackknife
end ExperimentLib
