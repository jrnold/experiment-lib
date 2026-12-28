/-
Park & Wager (arXiv:2604.24017v2), §5.3: computable proxies via covariates. The setting is §5.2
(`Local.lean`) under a product design, with the IPW estimator.

* `IPW`: exposure indicators `Tᵢ, Cᵢ ∈ {0, 1}` with `Tᵢ Cᵢ = 0`, `Tᵢ` a function of `W_{N_{i,1}}`,
  `Cᵢ` of `W_{N_{i,0}}`, `pᵢ = E Tᵢ > 0`, `qᵢ = E Cᵢ > 0`, potential outcomes `Yᵢ(1), Yᵢ(0)`;
  `ψᵢ = (Tᵢ/pᵢ) Yᵢ(1) − (Cᵢ/qᵢ) Yᵢ(0)`, `N_i = N_{i,1} ∪ N_{i,0}`. `IPW.E_psi` (`E ψᵢ = τᵢ`),
  `IPW.dependsOn_psi`, `IPW.N_nonempty` (`N_i ≠ ∅` follows from `pᵢ, qᵢ > 0` and `Tᵢ Cᵢ = 0`).
* Eq. (CE_form): `IPW.CE_form`. Eq. (proxy_form): `IPW.proxyForm`, `IPW.proxyForm_computable`.
  `E V̂ = UB + PE`: `E_vHat_eq_UB_add_PE`. The drop-and-recompute display after eq.
  (proxy_form): `IPW.dropProxy_eq_proxyForm_one`.
* Proposition 15 (oracle_bias_prop): `oracle_bias_trunc` (any bounded local `ψᵢ`, with
  `(νᵢ − 1)₊`), `oracle_bias` (`Nᵢ ≠ ∅`, as printed), `IPW.oracle_bias_prop` (the IPW setting).
  The printed bound fails for general bounded local `ψᵢ` when some `Nᵢ = ∅`:
  `oracle_bias_literal_false`.
* Proposition 16 (proxy_error_prop): `IPW.proxy_error_prop`.
* Tools: `oracleUB_sub_Var` (`UB − Var f = ∑_{B ≠ ∅} (#{k : B ∩ V_k ≠ ∅} − 1) E f_B²`),
  `Var_le_oracleUB` (the Poincaré inequality for the partition), `sq_sum_hoeffding_le` and
  `Var_sum_le_hStar` (at most `h_⋆` local statistics share a Hoeffding component),
  `sum_Var_intOut_le` (`∑_{k : i ∈ D_k} Var E[X | W_{−V_k}] ≤ (νᵢ − 1) Var X`).
* `dropProxy_sub_eq`, the algebra behind `IPW.dropProxy_eq_proxyForm_one`, shared with
  `IPWGeneral.lean`, which has these results on arbitrary measurable spaces (cited by
  `Paper.lean`).
-/
module

public import ExperimentLib.Statistics.DesignBased.Variance
public import ExperimentLib.Papers.NeymanJackknife.Local
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.LinearCombination
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace NeymanJackknife

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]

/-! ### Moment helpers -/

section Moments

variable {Ω : Type*} [Fintype Ω] (P : FiniteDesign Ω)

/-- [`E X² = (E X)² + Var X`](goal). -/
lemma FD_E_sq_eq (X : Ω → ℝ) : P.E (fun w => X w ^ 2) = P.E X ^ 2 + P.Var X := by
  rw [FiniteDesign.Var_eq]; ring

end Moments

variable (D : ∀ i, FiniteDesign (α i))

/-! ### Conditional expectations of local statistics -/

/-- If [`f` depends only on `W_N`](hyp:hf), so does [`E[f | W_{−A}]`](goal). -/
lemma dependsOn_intOut {N : Finset ι} {f : (∀ i, α i) → ℝ} (hf : DependsOn N f) (A : Finset ι) :
    DependsOn N (intOut D A f) := by
  rw [dependsOn_iff] at hf ⊢
  intro w w' hw
  unfold intOut
  refine (prodDesign D).E_congr fun v => hf _ _ fun j hj => ?_
  by_cases hjA : j ∈ A
  · simp [mergeOn, hjA]
  · simp [mergeOn, hjA, hw j hj]

/-- [`E[aX + bY | W_{−A}] = a E[X | W_{−A}] + b E[Y | W_{−A}]`](goal). -/
lemma intOut_lin (A : Finset ι) (a b : ℝ) (X Y : (∀ i, α i) → ℝ) :
    intOut D A (fun w => a * X w + b * Y w) = fun w => a * intOut D A X w + b * intOut D A Y w := by
  funext w
  unfold intOut
  rw [FiniteDesign.E_add, FiniteDesign.E_const_mul, FiniteDesign.E_const_mul]

/-- [`Var X = E(X − E[X | W_{−A}])² + Var E[X | W_{−A}]`](goal) (Pythagoras). -/
lemma Var_eq_resid_add_Var_intOut (A : Finset ι) (X : (∀ i, α i) → ℝ) :
    (prodDesign D).Var X = (prodDesign D).E (fun w => (X w - intOut D A X w) ^ 2)
      + (prodDesign D).Var (intOut D A X) := by
  unfold FiniteDesign.Var
  rw [E_intOut]
  exact E_sq_sub_eq_add_intOut D A X (fun _ => (prodDesign D).E X) (fun _ _ _ => rfl)

/-! ### The oracle upper bound and the partition -/

section Partition

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- [The oracle upper bound](goal) `UB = ∑ₖ E(f − E[f | W_{−V_k}])²` for [a partition](hyp:pt)
and [a statistic](hyp:f). -/
noncomputable def oracleUB (pt : ι → κ) (f : (∀ i, α i) → ℝ) : ℝ :=
  ∑ k, (prodDesign D).E (fun w => (f w - intOut D (part pt k) f w) ^ 2)

/-- [The number of parts that meet `B`](goal), `#{k : B ∩ V_k ≠ ∅}`. -/
def partCount (pt : ι → κ) (B : Finset ι) : ℕ :=
  (Finset.univ.filter (fun k => ¬ Disjoint (part pt k) B)).card

omit [DecidableEq ι] [Fintype κ] in
lemma mem_part_self (pt : ι → κ) (j : ι) : j ∈ part pt (pt j) := by simp [part]

lemma one_le_partCount (pt : ι → κ) {B : Finset ι} (hB : B.Nonempty) : 1 ≤ partCount pt B := by
  obtain ⟨j, hj⟩ := hB
  refine Finset.card_pos.mpr ⟨pt j, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact Finset.not_disjoint_iff.mpr ⟨j, mem_part_self pt j, hj⟩

lemma partCount_empty (pt : ι → κ) : partCount pt ∅ = 0 := by simp [partCount]

/-- [`UB = ∑_B #{k : B ∩ V_k ≠ ∅} E f_B²`](goal). -/
theorem oracleUB_eq_sum (pt : ι → κ) (f : (∀ i, α i) → ℝ) :
    oracleUB D pt f
      = ∑ B : Finset ι, (partCount pt B : ℝ)
      * (prodDesign D).E (fun w => hoeffding D f B w ^ 2) := by
  unfold oracleUB
  simp only [E_sq_sub_intOut, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

/-- [`UB − Var f = ∑_{B ≠ ∅} (#{k : B ∩ V_k ≠ ∅} − 1) E f_B²`](goal). -/
theorem oracleUB_sub_Var (pt : ι → κ) (f : (∀ i, α i) → ℝ) :
    oracleUB D pt f - (prodDesign D).Var f
      = ∑ B ∈ Finset.univ.filter (fun B : Finset ι => B.Nonempty),
          ((partCount pt B : ℝ) - 1) * (prodDesign D).E (fun w => hoeffding D f B w ^ 2) := by
  rw [oracleUB_eq_sum, Var_eq_sum_hoeffding,
    ← Finset.sum_filter_of_ne (p := fun B : Finset ι => B.Nonempty) (s := Finset.univ)
      (f := fun B => (partCount pt B : ℝ) * (prodDesign D).E (fun w => hoeffding D f B w ^ 2)),
    ← Finset.sum_sub_distrib]
  · exact Finset.sum_congr rfl fun B _ => by ring
  · intro B _ hne
    by_contra hB
    rw [Finset.not_nonempty_iff_eq_empty] at hB
    subst hB
    simp [partCount_empty] at hne

/-- **The Poincaré inequality for a partition**: [`Var f ≤ UB`](goal). -/
theorem Var_le_oracleUB (pt : ι → κ) (f : (∀ i, α i) → ℝ) :
    (prodDesign D).Var f ≤ oracleUB D pt f := by
  have h := oracleUB_sub_Var D pt f
  have : 0 ≤ oracleUB D pt f - (prodDesign D).Var f := by
    rw [h]
    refine Finset.sum_nonneg fun B hB =>
      mul_nonneg ?_ ((prodDesign D).E_nonneg fun _ => sq_nonneg _)
    have := one_le_partCount pt (Finset.mem_filter.mp hB).2
    have : (1 : ℝ) ≤ partCount pt B := by exact_mod_cast this
    linarith
  linarith

end Partition

/-! ### Local statistics share Hoeffding components with at most `h_⋆` others -/

section Local

variable {U : Type*} [Fintype U] [DecidableEq U] {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [∀ i, Fintype (α i)] [DecidableEq U] in
lemma mem_halo {N : U → Finset ι} {A : Finset ι} {i : U} : i ∈ halo N A ↔ ¬ Disjoint (N i) A := by
  simp [halo]

omit [∀ i, Fintype (α i)] [DecidableEq U] in
/-- [At most `h_⋆` units have `B ⊆ Nᵢ`](goal) for [nonempty `B`](hyp:hB). -/
lemma card_filter_subset_le_hStar (N : U → Finset ι) (s : Finset U) {B : Finset ι}
    (hB : B.Nonempty) : (s.filter (fun i => B ⊆ N i)).card ≤ hStar N := by
  obtain ⟨j, hj⟩ := hB
  refine le_trans ?_ (Finset.le_sup (f := fun j : ι => (halo N {j}).card) (Finset.mem_univ j))
  refine Finset.card_le_card fun i hi => ?_
  have hi := (Finset.mem_filter.mp hi).2
  simp only [halo, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Finset.not_disjoint_iff.mpr ⟨j, hi hj, Finset.mem_singleton_self j⟩

omit [DecidableEq U] in
/-- **Local Cauchy–Schwarz.** For [statistics `gᵢ` depending on `W_{Nᵢ}`](hyp:hg) and [nonempty
`B`](hyp:hB), [`(∑_{i ∈ s} (gᵢ)_B)² ≤ h_⋆ ∑_{i ∈ s, B ⊆ Nᵢ} (gᵢ)_B²`](goal). -/
theorem sq_sum_hoeffding_le (N : U → Finset ι) (g : U → (∀ i, α i) → ℝ)
    (hg : ∀ i, DependsOn (N i) (g i)) (s : Finset U) {B : Finset ι} (hB : B.Nonempty)
    (w : ∀ i, α i) :
    (∑ i ∈ s, hoeffding D (g i) B w) ^ 2
      ≤ (hStar N : ℝ) * ∑ i ∈ s.filter (fun i => B ⊆ N i), hoeffding D (g i) B w ^ 2 := by
  have h1 : ∑ i ∈ s, hoeffding D (g i) B w
      = ∑ i ∈ s.filter (fun i => B ⊆ N i), hoeffding D (g i) B w := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · exact hoeffding_eq_zero_of_not_subset D (hg i) h w
  rw [h1]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_subset_le_hStar N s hB)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

omit [DecidableEq U] in
/-- [`Var(∑_{i ∈ s} gᵢ) ≤ h_⋆ ∑_{i ∈ s} Var gᵢ`](goal) for [statistics `gᵢ` depending on
`W_{Nᵢ}`](hyp:hg). -/
theorem Var_sum_le_hStar (N : U → Finset ι) (g : U → (∀ i, α i) → ℝ)
    (hg : ∀ i, DependsOn (N i) (g i)) (s : Finset U) :
    (prodDesign D).Var (fun w => ∑ i ∈ s, g i w)
      ≤ (hStar N : ℝ) * ∑ i ∈ s, (prodDesign D).Var (g i) := by
  have hc : (prodDesign D).Var (fun w => ∑ i ∈ s, g i w)
      = (prodDesign D).Var (fun w => ∑ i ∈ s, (fun _ => (1 : ℝ)) i * g i w) :=
    (prodDesign D).Var_congr fun w => by simp
  rw [hc, Var_sum_eq]
  simp only [one_mul, Var_eq_sum_hoeffding, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun B hB => ?_
  have hB' := (Finset.mem_filter.mp hB).2
  calc (prodDesign D).E (fun w => (∑ i ∈ s, hoeffding D (g i) B w) ^ 2)
      ≤ (prodDesign D).E (fun w => (hStar N : ℝ)
          * ∑ i ∈ s.filter (fun i => B ⊆ N i), hoeffding D (g i) B w ^ 2) :=
        FiniteDesign.E_mono _ fun w => sq_sum_hoeffding_le D N g hg s hB' w
    _ = ∑ i ∈ s.filter (fun i => B ⊆ N i),
          (hStar N : ℝ) * (prodDesign D).E (fun w => hoeffding D (g i) B w ^ 2) := by
        rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum, Finset.mul_sum]
    _ ≤ ∑ i ∈ s, (hStar N : ℝ) * (prodDesign D).E (fun w => hoeffding D (g i) B w ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          mul_nonneg (Nat.cast_nonneg _) ((prodDesign D).E_nonneg fun _ => sq_nonneg _)

omit [Fintype U] [DecidableEq U] in
/-- [Each part meeting a nonempty `B ⊆ Nᵢ` meets `Nᵢ`](goal): `#{k : B ∩ V_k ≠ ∅} ≤ νᵢ`. -/
lemma partCount_le_nu (N : U → Finset ι) (pt : ι → κ) {B : Finset ι} {i : U} (hBi : B ⊆ N i) :
    partCount pt B ≤ nu N pt i := by
  refine Finset.card_le_card fun k hk => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  obtain ⟨j, hjk, hjB⟩ := Finset.not_disjoint_iff.mp hk
  exact Finset.not_disjoint_iff.mpr ⟨j, hBi hjB, hjk⟩

omit [Fintype U] [DecidableEq U] in
/-- [`νᵢ ≥ 1`](goal) when [`Nᵢ ≠ ∅`](hyp:h). -/
lemma one_le_nu_cov (N : U → Finset ι) (pt : ι → κ) {i : U} (h : (N i).Nonempty) : 1
    ≤ nu N pt i := by
  obtain ⟨j, hj⟩ := h
  refine Finset.card_pos.mpr ⟨pt j, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact Finset.not_disjoint_iff.mpr ⟨j, hj, mem_part_self pt j⟩

omit [DecidableEq U] in
/-- [`τ̂ = n⁻¹ ∑ᵢ ψᵢ` has Hoeffding components `τ̂_B = n⁻¹ ∑ᵢ (ψᵢ)_B`](goal). -/
lemma hoeffding_tauHat (ψ : U → (∀ i, α i) → ℝ) (B : Finset ι) (w : ∀ i, α i) :
    hoeffding D (tauHat ψ) B w = (1 / (Fintype.card U : ℝ)) * ∑ i, hoeffding D (ψ i) B w := by
  have h : tauHat ψ = fun v => ∑ i ∈ Finset.univ,
      (fun _ => (1 / (Fintype.card U : ℝ))) i * ψ i v :=
    funext fun v => by simp [tauHat, Finset.mul_sum]
  rw [h, hoeffding_sum, Finset.mul_sum]

/-! ### Proposition 15 (oracle_bias_prop) -/

omit [DecidableEq U] in
/-- **Proposition 15, general local statistics.** For [unit statistics `ψᵢ` depending on
`W_{Nᵢ}`](hyp:hψ) with [`|ψᵢ| ≤ C`](hyp:hC), [`0 ≤ UB − Var τ̂ ≤ (C² h_⋆/n²) ∑ᵢ (νᵢ − 1)₊`](goal)
(natural-number subtraction, so a unit with `Nᵢ = ∅` contributes `0`, not `−1`). -/
theorem oracle_bias_trunc (N : U → Finset ι) (pt : ι → κ) (ψ : U → (∀ i, α i) → ℝ)
    (hψ : ∀ i, DependsOn (N i) (ψ i)) (C : ℝ) (hC : ∀ i w, |ψ i w| ≤ C) :
    0 ≤ oracleUB D pt (tauHat ψ) - (prodDesign D).Var (tauHat ψ) ∧
      oracleUB D pt (tauHat ψ) - (prodDesign D).Var (tauHat ψ)
        ≤ C ^ 2 * hStar N / (Fintype.card U : ℝ) ^ 2 * ∑ i, ((nu N pt i - 1 : ℕ) : ℝ) := by
  set n : ℝ := (Fintype.card U : ℝ)
  set h : ℝ := (hStar N : ℝ)
  set t : U → ℝ := fun i => ((nu N pt i - 1 : ℕ) : ℝ)
  set eψ : U → Finset ι → ℝ := fun i B => (prodDesign D).E (fun w => hoeffding D (ψ i) B w ^ 2)
  have heψ : ∀ i B, 0 ≤ eψ i B := fun i B => (prodDesign D).E_nonneg fun _ => sq_nonneg _
  have ht : ∀ i, 0 ≤ t i := fun i => Nat.cast_nonneg _
  have hh : 0 ≤ h := Nat.cast_nonneg _
  have hc1 : ∀ B ∈ Finset.univ.filter (fun B : Finset ι => B.Nonempty),
      0 ≤ (partCount pt B : ℝ) - 1 := fun B hB => by
    have := one_le_partCount pt (Finset.mem_filter.mp hB).2
    have : (1 : ℝ) ≤ partCount pt B := by exact_mod_cast this
    linarith
  rw [oracleUB_sub_Var]
  refine ⟨Finset.sum_nonneg fun B hB =>
    mul_nonneg (hc1 B hB) ((prodDesign D).E_nonneg fun _ => sq_nonneg _), ?_⟩
  -- the bound for one component
  have hB : ∀ B ∈ Finset.univ.filter (fun B : Finset ι => B.Nonempty),
      ((partCount pt B : ℝ) - 1) * (prodDesign D).E (fun w => hoeffding D (tauHat ψ) B w ^ 2)
        ≤ (1 / n) ^ 2 * h * ∑ i, t i * eψ i B := by
    intro B hBmem
    have hBne := (Finset.mem_filter.mp hBmem).2
    set S := Finset.univ.filter (fun i => B ⊆ N i)
    have he : (prodDesign D).E (fun w => hoeffding D (tauHat ψ) B w ^ 2)
        ≤ (1 / n) ^ 2 * h * ∑ i ∈ S, eψ i B := by
      calc (prodDesign D).E (fun w => hoeffding D (tauHat ψ) B w ^ 2)
          = (prodDesign D).E (fun w => (1 / n) ^ 2 * (∑ i, hoeffding D (ψ i) B w) ^ 2) :=
            (prodDesign D).E_congr fun w => by rw [hoeffding_tauHat, mul_pow]
        _ ≤ (prodDesign D).E (fun w => (1 / n) ^ 2 * (h * ∑ i ∈ S, hoeffding D (ψ i) B w ^ 2)) :=
            FiniteDesign.E_mono _ fun w => mul_le_mul_of_nonneg_left
              (sq_sum_hoeffding_le D N ψ hψ Finset.univ hBne w) (sq_nonneg _)
        _ = (1 / n) ^ 2 * h * ∑ i ∈ S, eψ i B := by
            rw [FiniteDesign.E_const_mul, FiniteDesign.E_const_mul, FiniteDesign.E_sum, mul_assoc]
    have hct : ∀ i ∈ S, (partCount pt B : ℝ) - 1 ≤ t i := by
      intro i hi
      have hle := partCount_le_nu N pt (Finset.mem_filter.mp hi).2
      have h1 := one_le_partCount pt hBne
      have hcast : ((nu N pt i - 1 : ℕ) : ℝ) + 1 = nu N pt i := by
        exact_mod_cast Nat.sub_add_cancel (h1.trans hle)
      have : (partCount pt B : ℝ) ≤ nu N pt i := by exact_mod_cast hle
      simp only [t]; linarith
    calc ((partCount pt B : ℝ) - 1) * (prodDesign D).E (fun w => hoeffding D (tauHat ψ) B w ^ 2)
        ≤ ((partCount pt B : ℝ) - 1) * ((1 / n) ^ 2 * h * ∑ i ∈ S, eψ i B) :=
          mul_le_mul_of_nonneg_left he (hc1 B hBmem)
      _ = (1 / n) ^ 2 * h * ∑ i ∈ S, ((partCount pt B : ℝ) - 1) * eψ i B := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ (1 / n) ^ 2 * h * ∑ i ∈ S, t i * eψ i B :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_right (hct i hi) (heψ i B)) (by positivity)
      _ ≤ (1 / n) ^ 2 * h * ∑ i, t i * eψ i B :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun i _ _ => mul_nonneg (ht i) (heψ i B)) (by positivity)
  calc ∑ B ∈ Finset.univ.filter (fun B : Finset ι => B.Nonempty),
        ((partCount pt B : ℝ) - 1) * (prodDesign D).E (fun w => hoeffding D (tauHat ψ) B w ^ 2)
      ≤ ∑ B ∈ Finset.univ.filter (fun B : Finset ι => B.Nonempty),
          (1 / n) ^ 2 * h * ∑ i, t i * eψ i B := Finset.sum_le_sum hB
    _ = (1 / n) ^ 2 * h * ∑ i, t i * (prodDesign D).Var (ψ i) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Var_eq_sum_hoeffding, Finset.mul_sum]
    _ ≤ (1 / n) ^ 2 * h * ∑ i, t i * C ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (Statistics.DesignBased.Var_le_sq_of_abs_le _ _ _ (hC i))
            (ht i)) (by positivity)
    _ = C ^ 2 * h / n ^ 2 * ∑ i, t i := by
        rw [← Finset.sum_mul]; ring

omit [DecidableEq U] in
/-- **Proposition 15 (oracle_bias_prop).** For [unit statistics `ψᵢ` depending on
`W_{Nᵢ}`](hyp:hψ) with [`Nᵢ ≠ ∅`](hyp:hN) and [`|ψᵢ| ≤ C`](hyp:hC), [`0 ≤ UB − Var τ̂ ≤ (C²
h_⋆/n²) ∑ᵢ (νᵢ − 1)`](goal). The hypothesis `Nᵢ ≠ ∅` is not in the paper; without it the bound
can fail (`oracle_bias_literal_false`). The IPW setting supplies it (`IPW.N_nonempty`). -/
theorem oracle_bias (N : U → Finset ι) (pt : ι → κ) (ψ : U → (∀ i, α i) → ℝ)
    (hψ : ∀ i, DependsOn (N i) (ψ i)) (hN : ∀ i, (N i).Nonempty) (C : ℝ)
    (hC : ∀ i w, |ψ i w| ≤ C) :
    0 ≤ oracleUB D pt (tauHat ψ) - (prodDesign D).Var (tauHat ψ) ∧
      oracleUB D pt (tauHat ψ) - (prodDesign D).Var (tauHat ψ)
        ≤ C ^ 2 * hStar N / (Fintype.card U : ℝ) ^ 2 * ∑ i, ((nu N pt i : ℝ) - 1) := by
  obtain ⟨h0, h1⟩ := oracle_bias_trunc D N pt ψ hψ C hC
  refine ⟨h0, h1.trans (le_of_eq ?_)⟩
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_sub (one_le_nu_cov N pt (hN i)), Nat.cast_one]

/-! ### Variance of conditional expectations over the parts -/

omit [Fintype U] [DecidableEq U] in
/-- [`∑_{k : i ∈ D_k} Var E[X | W_{−V_k}] ≤ (νᵢ − 1) Var X`](goal) for [`X` depending on
`W_{Nᵢ}`](hyp:hX) (the step of Proposition 16 that uses Theorem 11). -/
theorem sum_Var_intOut_le (N : U → Finset ι) (pt : ι → κ) (i : U) (X : (∀ i, α i) → ℝ)
    (hX : DependsOn (N i) X) :
    ∑ k ∈ Finset.univ.filter (fun k => ¬ Disjoint (N i) (part pt k)),
        (prodDesign D).Var (intOut D (part pt k) X)
      ≤ ((nu N pt i : ℝ) - 1) * (prodDesign D).Var X := by
  set F := Finset.univ.filter (fun k => ¬ Disjoint (N i) (part pt k))
  set r : κ → ℝ := fun k => (prodDesign D).E (fun w => (X w - intOut D (part pt k) X w) ^ 2)
  have hsum : ∑ k ∈ F, (prodDesign D).Var (intOut D (part pt k) X)
      = ∑ k ∈ F, ((prodDesign D).Var X - r k) :=
    Finset.sum_congr rfl fun k _ => by rw [Var_eq_resid_add_Var_intOut D (part pt k) X]; ring
  have hF : ∑ k ∈ F, r k = oracleUB D pt X := by
    refine Finset.sum_filter_of_ne fun k _ hk => ?_
    intro hdis
    apply hk
    simp only [r]
    rw [intOut_of_dependsOn D hX hdis.symm]
    simp
  have hP := Var_le_oracleUB D pt X
  rw [hsum, Finset.sum_sub_distrib, hF, Finset.sum_const, nsmul_eq_mul]
  have : (F.card : ℝ) = nu N pt i := rfl
  rw [this]
  linarith

end Local

/-! ### The IPW setting -/

section IPWSetting

variable {U : Type*} [Fintype U] [DecidableEq U] {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [Fintype ι] in
/-- **The drop-and-recompute display after eq. (proxy_form)**, for [unit statistics `aᵢ −
bᵢ`](hyp:a,b): [`(n − |H_A|)⁻¹ ∑_{i ∉ H_A} (aᵢ − bᵢ) = n⁻¹ ∑_{i ∉ H_A} (aᵢ − bᵢ) + n⁻¹ ∑_{i ∈
H_A} (μ̂₁ − μ̂₀)`](goal), `μ̂₁` and `μ̂₀` the averages of the `aⱼ` and `bⱼ` over `j ∉ H_A`. (With
Lean's `1/0 = 0` it also holds when `|H_A| = n`.) -/
theorem dropProxy_sub_eq {α : ι → Type*} (N : U → Finset ι) (a b : U → (∀ i, α i) → ℝ)
    (A : Finset ι) (w : ∀ i, α i) :
    dropProxy N (fun i w => a i w - b i w) A w
      = (1 / (Fintype.card U : ℝ)) * ∑ i ∈ (halo N A)ᶜ, (a i w - b i w)
        + (1 / (Fintype.card U : ℝ)) * ∑ _i ∈ halo N A,
            ((1 / ((Fintype.card U : ℝ) - (halo N A).card)) * ∑ j ∈ (halo N A)ᶜ, a j w
              - (1 / ((Fintype.card U : ℝ) - (halo N A).card)) * ∑ j ∈ (halo N A)ᶜ, b j w) := by
  set H := halo N A
  set S := ∑ i ∈ Hᶜ, (a i w - b i w)
  have hS : ∑ j ∈ Hᶜ, a j w - ∑ j ∈ Hᶜ, b j w = S := by
    rw [← Finset.sum_sub_distrib]
  rw [← mul_sub, hS, Finset.sum_const, nsmul_eq_mul]
  unfold dropProxy
  change 1 / ((Fintype.card U : ℝ) - H.card) * S = _
  by_cases h0 : (Fintype.card U : ℝ) - H.card = 0
  · have hcard : (Hᶜ).card = 0 := by
      rw [Finset.card_compl]
      have : (Fintype.card U : ℝ) = H.card := by linarith
      have : Fintype.card U = H.card := by exact_mod_cast this
      omega
    have : S = 0 := by
      simp only [S, Finset.card_eq_zero.mp hcard, Finset.sum_empty]
    rw [h0, this]; simp
  · have hn : (Fintype.card U : ℝ) ≠ 0 := by
      intro hn
      have : H.card ≤ Fintype.card U := Finset.card_le_univ H
      have : (H.card : ℝ) ≤ Fintype.card U := by exact_mod_cast this
      have : (0 : ℝ) ≤ H.card := Nat.cast_nonneg _
      apply h0; linarith
    field_simp
    ring

/-- [The IPW structure of §5.2](goal) under [a product design](hyp:D): exposure indicators `Tᵢ, Cᵢ ∈
{0, 1}` with `Tᵢ Cᵢ = 0`, `Tᵢ` a function of `W_{N_{i,1}}` and `Cᵢ` of `W_{N_{i,0}}`, positive
propensities `pᵢ = E Tᵢ`, `qᵢ = E Cᵢ`, and potential outcomes `Yᵢ(1) = Yᵢ(Z = 1ₙ)`, `Yᵢ(0)`. -/
structure IPW (D : ∀ i, FiniteDesign (α i)) (U : Type*) where
  /-- The treated-exposure indicator `Tᵢ`. -/
  T : U → (∀ i, α i) → ℝ
  /-- The control-exposure indicator `Cᵢ`. -/
  C : U → (∀ i, α i) → ℝ
  /-- `N_{i,1}`: `Tᵢ` reads `W_{N_{i,1}}`. -/
  N1 : U → Finset ι
  /-- `N_{i,0}`: `Cᵢ` reads `W_{N_{i,0}}`. -/
  N0 : U → Finset ι
  /-- The potential outcome `Yᵢ(Z = 1ₙ)`. -/
  Y1 : U → ℝ
  /-- The potential outcome `Yᵢ(Z = 0ₙ)`. -/
  Y0 : U → ℝ
  T01 : ∀ i w, T i w = 0 ∨ T i w = 1
  C01 : ∀ i w, C i w = 0 ∨ C i w = 1
  TC : ∀ i w, T i w * C i w = 0
  depT : ∀ i, DependsOn (N1 i) (T i)
  depC : ∀ i, DependsOn (N0 i) (C i)
  p_pos : ∀ i, 0 < (prodDesign D).E (T i)
  q_pos : ∀ i, 0 < (prodDesign D).E (C i)

namespace IPW

variable {D} (M : IPW D U)

/-- [`pᵢ = Pr(Tᵢ = 1)`](goal). -/
noncomputable def p (i : U) : ℝ := (prodDesign D).E (M.T i)

/-- [`qᵢ = Pr(Cᵢ = 1)`](goal). -/
noncomputable def q (i : U) : ℝ := (prodDesign D).E (M.C i)

/-- [`Nᵢ = N_{i,1} ∪ N_{i,0}`](goal). -/
def N (i : U) : Finset ι := M.N1 i ∪ M.N0 i

/-- [The IPW unit statistic `ψᵢ = (Tᵢ/pᵢ) Yᵢ(1) − (Cᵢ/qᵢ) Yᵢ(0)`](goal). -/
noncomputable def psi (i : U) (w : ∀ i, α i) : ℝ :=
    M.T i w / M.p i * M.Y1 i - M.C i w / M.q i * M.Y0 i

/-- [`τᵢ = Yᵢ(1) − Yᵢ(0)`](goal). -/
def tau (i : U) : ℝ := M.Y1 i - M.Y0 i

omit [Fintype U] [DecidableEq U] in
lemma p_pos' (i : U) : 0 < M.p i := M.p_pos i
omit [Fintype U] [DecidableEq U] in
lemma q_pos' (i : U) : 0 < M.q i := M.q_pos i

omit [Fintype U] [DecidableEq U] in
lemma psi_eq (i : U) : M.psi i = fun w =>
    (M.Y1 i / M.p i) * M.T i w + (-(M.Y0 i / M.q i)) * M.C i w :=
  funext fun w => by unfold psi; ring

omit [Fintype U] [DecidableEq U] in
/-- **IPW is unbiased**: [`E ψᵢ = τᵢ`](goal). -/
theorem E_psi (i : U) : (prodDesign D).E (M.psi i) = M.tau i := by
  rw [psi_eq, FiniteDesign.E_add, FiniteDesign.E_const_mul, FiniteDesign.E_const_mul]
  have hp := (M.p_pos' i).ne'
  have hq := (M.q_pos' i).ne'
  change M.Y1 i / M.p i * M.p i + -(M.Y0 i / M.q i) * M.q i = M.tau i
  unfold tau
  field_simp
  ring

omit [Fintype U] [DecidableEq U] in
/-- [`ψᵢ` is a function of `W_{Nᵢ}`](goal). -/
theorem dependsOn_psi (i : U) : DependsOn (M.N i) (M.psi i) := by
  rw [dependsOn_iff]
  intro w w' hw
  have hT := (dependsOn_iff _ _).mp (M.depT i) w w' fun j hj => hw j (Finset.mem_union_left _ hj)
  have hC := (dependsOn_iff _ _).mp (M.depC i) w w' fun j hj => hw j (Finset.mem_union_right _ hj)
  simp only [psi, hT, hC]

omit [Fintype U] [DecidableEq U] in
/-- [Some assignment has `Tᵢ = 1`](goal), since `pᵢ > 0`. -/
lemma exists_T_eq_one (i : U) : ∃ w, M.T i w = 1 := by
  by_contra h
  push Not at h
  have : (prodDesign D).E (M.T i) = 0 := by
    rw [(prodDesign D).E_congr (Y := fun _ => (0 : ℝ)) fun w => (M.T01 i w).resolve_right (h w),
      FiniteDesign.E_const]
  linarith [M.p_pos i]

omit [Fintype U] [DecidableEq U] in
/-- [Some assignment has `Cᵢ = 1`](goal), since `qᵢ > 0`. -/
lemma exists_C_eq_one (i : U) : ∃ w, M.C i w = 1 := by
  by_contra h
  push Not at h
  have : (prodDesign D).E (M.C i) = 0 := by
    rw [(prodDesign D).E_congr (Y := fun _ => (0 : ℝ)) fun w => (M.C01 i w).resolve_right (h w),
      FiniteDesign.E_const]
  linarith [M.q_pos i]

omit [Fintype U] [DecidableEq U] in
/-- [`N_{i,1} ≠ ∅`](goal): otherwise `Tᵢ` is constant, hence `Tᵢ ≡ 1` and `Cᵢ ≡ 0`, against
`qᵢ > 0`. -/
theorem N1_nonempty (i : U) : (M.N1 i).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  obtain ⟨w0, hw0⟩ := M.exists_T_eq_one i
  have hT : ∀ w, M.T i w = 1 := fun w => by
    rw [← hw0]
    exact (dependsOn_iff _ _).mp (M.depT i) w w0 fun j hj => by simp [h] at hj
  have : (prodDesign D).E (M.C i) = 0 := by
    rw [(prodDesign D).E_congr (Y := fun _ => (0 : ℝ)) fun w => by
      have := M.TC i w; rw [hT w, one_mul] at this; exact this, FiniteDesign.E_const]
  linarith [M.q_pos i]

omit [Fintype U] [DecidableEq U] in
/-- [`N_{i,0} ≠ ∅`](goal), symmetrically. -/
theorem N0_nonempty (i : U) : (M.N0 i).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  obtain ⟨w0, hw0⟩ := M.exists_C_eq_one i
  have hC : ∀ w, M.C i w = 1 := fun w => by
    rw [← hw0]
    exact (dependsOn_iff _ _).mp (M.depC i) w w0 fun j hj => by simp [h] at hj
  have : (prodDesign D).E (M.T i) = 0 := by
    rw [(prodDesign D).E_congr (Y := fun _ => (0 : ℝ)) fun w => by
      have := M.TC i w; rw [hC w, mul_one] at this; exact this, FiniteDesign.E_const]
  linarith [M.p_pos i]

omit [Fintype U] [DecidableEq U] in
/-- [`Nᵢ ≠ ∅`](goal) in the IPW setting. -/
theorem N_nonempty (i : U) : (M.N i).Nonempty :=
  (M.N1_nonempty i).mono Finset.subset_union_left

/-! #### Eq. (CE_form) and eq. (proxy_form) -/

omit [Fintype U] [DecidableEq U] in
/-- [`E[ψᵢ | W_{−A}] = (p̃ᵢ/pᵢ) Yᵢ(1) − (q̃ᵢ/qᵢ) Yᵢ(0)`](goal) with `p̃ᵢ = E[Tᵢ | W_{−A}]`. -/
lemma intOut_psi (A : Finset ι) (i : U) (w : ∀ i, α i) :
    intOut D A (M.psi i) w
      = intOut D A (M.T i) w / M.p i * M.Y1 i - intOut D A (M.C i) w / M.q i * M.Y0 i := by
  rw [psi_eq, intOut_lin]
  ring

/-- **Eq. (CE_form).** [`E[τ̂ | W_{−A}] = n⁻¹ ∑_{i ∉ H_A} ψᵢ + n⁻¹ ∑_{i ∈ H_A} ((p̃ᵢ/pᵢ) Yᵢ(1) −
(q̃ᵢ/qᵢ) Yᵢ(0))`](goal) for [any set of coordinates](hyp:A). -/
theorem CE_form (A : Finset ι) (w : ∀ i, α i) :
    intOut D A (tauHat M.psi) w
      = (1 / (Fintype.card U : ℝ)) * ∑ i ∈ (halo M.N A)ᶜ, M.psi i w
        + (1 / (Fintype.card U : ℝ)) * ∑ i ∈ halo M.N A,
            (intOut D A (M.T i) w / M.p i * M.Y1 i - intOut D A (M.C i) w / M.q i * M.Y0 i) := by
  have h : tauHat M.psi = fun v => (1 / (Fintype.card U : ℝ)) * ∑ i ∈ Finset.univ, M.psi i v :=
    rfl
  rw [h, intOut_const_mul, intOut_sum]
  beta_reduce
  rw [← mul_add, ← Finset.sum_compl_add_sum (halo M.N A)]
  congr 2
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hdis : Disjoint (M.N i) A := by
      rw [Finset.mem_compl, mem_halo, not_not] at hi; exact hi
    rw [intOut_of_dependsOn D (M.dependsOn_psi i) hdis.symm]
  · exact Finset.sum_congr rfl fun i _ => M.intOut_psi A i w

/-- [The proxy of eq. (proxy_form)](goal): `f^{(−A)} = n⁻¹ ∑_{i ∉ H_A} ψᵢ + n⁻¹ ∑_{i ∈ H_A}
((p̃ᵢ/pᵢ) μ̂ᵢ₁ − (q̃ᵢ/qᵢ) μ̂ᵢ₀)` for [a set of coordinates](hyp:A) and [imputations](hyp:m1,m0). -/
noncomputable def proxyForm (A : Finset ι) (m1 m0 : U → ℝ) (w : ∀ i, α i) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i ∈ (halo M.N A)ᶜ, M.psi i w
    + (1 / (Fintype.card U : ℝ)) * ∑ i ∈ halo M.N A,
        (intOut D A (M.T i) w / M.p i * m1 i - intOut D A (M.C i) w / M.q i * m0 i)

/-- [The proxy of eq. (proxy_form) is computable from `W_{−A}`](goal) for [deterministic
imputations](hyp:m1,m0). -/
theorem proxyForm_computable (A : Finset ι) (m1 m0 : U → ℝ) :
    DepOutside A (M.proxyForm A m1 m0) := by
  intro w w' hw
  unfold proxyForm
  congr 2
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hdis : Disjoint (M.N i) A := by
      rw [Finset.mem_compl, mem_halo, not_not] at hi; exact hi
    exact (dependsOn_iff _ _).mp (M.dependsOn_psi i) w w' fun j hj =>
      hw j (Finset.disjoint_left.mp hdis hj)
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [depOutside_intOut D A (M.T i) w w' hw, depOutside_intOut D A (M.C i) w w' hw]

/-- **The drop-and-recompute display after eq. (proxy_form).** [`(n − |H_A|)⁻¹ ∑_{i ∉ H_A} ψᵢ =
n⁻¹ ∑_{i ∉ H_A} ψᵢ + n⁻¹ ∑_{i ∈ H_A} (μ̂₁ − μ̂₀)`](goal) with `μ̂₁ = (n − |H_A|)⁻¹ ∑_{j ∉ H_A}
(Tⱼ/pⱼ) Yⱼ(1)` and `μ̂₀` likewise (eq. (drop_recompute_mu_hat)): eq. (proxy_form) with `p̃ᵢ/pᵢ`,
`q̃ᵢ/qᵢ` replaced by `1`, for [any set of coordinates](hyp:A). (With Lean's `1/0 = 0` it also
holds when `|H_A| = n`.) -/
theorem dropProxy_eq_proxyForm_one (A : Finset ι) (w : ∀ i, α i) :
    dropProxy M.N M.psi A w
      = (1 / (Fintype.card U : ℝ)) * ∑ i ∈ (halo M.N A)ᶜ, M.psi i w
        + (1 / (Fintype.card U : ℝ)) * ∑ _i ∈ halo M.N A,
            ((1 / ((Fintype.card U : ℝ) - (halo M.N A).card))
                * ∑ j ∈ (halo M.N A)ᶜ, M.T j w / M.p j * M.Y1 j
              - (1 / ((Fintype.card U : ℝ) - (halo M.N A).card))
                * ∑ j ∈ (halo M.N A)ᶜ, M.C j w / M.q j * M.Y0 j) :=
  dropProxy_sub_eq M.N _ _ A w

/-- [The oracle-plus-proxy decomposition `E V̂ = UB + PE`](goal) (the display before Proposition
15), for [proxies computable from `W_{−V_k}`](hyp:hg). -/
theorem E_vHat_eq_UB_add_PE (pt : ι → κ) (f : (∀ i, α i) → ℝ) (g : κ → (∀ i, α i) → ℝ)
    (hg : ∀ k, DepOutside (part pt k) (g k)) :
    ∑ k, (prodDesign D).E (fun w => (f w - g k w) ^ 2)
      = oracleUB D pt f
        + ∑ k, (prodDesign D).E (fun w => (g k w - intOut D (part pt k) f w) ^ 2) := by
  unfold oracleUB
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [E_sq_sub_eq_add_intOut D (part pt k) f (g k) (hg k)]
  congr 1
  exact (prodDesign D).E_congr fun w => by ring

/-! #### Proposition 15 in the IPW setting -/

omit [DecidableEq U] in
/-- **Proposition 15 (oracle_bias_prop), IPW setting.** For [the IPW estimator](hyp:M) with
[`|ψᵢ| ≤ C`](hyp:hC), [`0 ≤ UB − Var τ̂ ≤ (C² h_⋆/n²) ∑ᵢ (νᵢ − 1)`](goal), as printed. -/
theorem oracle_bias_prop (pt : ι → κ) (C : ℝ) (hC : ∀ i w, |M.psi i w| ≤ C) :
    0 ≤ oracleUB D pt (tauHat M.psi) - (prodDesign D).Var (tauHat M.psi) ∧
      oracleUB D pt (tauHat M.psi) - (prodDesign D).Var (tauHat M.psi)
        ≤ C ^ 2 * hStar M.N / (Fintype.card U : ℝ) ^ 2 * ∑ i, ((nu M.N pt i : ℝ) - 1) :=
  oracle_bias D M.N pt M.psi M.dependsOn_psi M.N_nonempty C hC

/-! #### Proposition 16 (proxy_error_prop) -/

/-- [`ψ̂ᵢₖ = (Tᵢ/pᵢ)(Yᵢ(1) − μ̂ᵢ₁^{(−V_k)}) − (Cᵢ/qᵢ)(Yᵢ(0) − μ̂ᵢ₀^{(−V_k)})`](goal) for
[deterministic imputations](hyp:μ1,μ0). -/
noncomputable def psiHat (μ1 μ0 : κ → U → ℝ) (k : κ) (i : U) (w : ∀ i, α i) : ℝ :=
  M.T i w / M.p i * (M.Y1 i - μ1 k i) - M.C i w / M.q i * (M.Y0 i - μ0 k i)

/-- [The proxy error `PE = ∑ₖ E(f^{(−V_k)} − E[τ̂ | W_{−V_k}])²`](goal) of the eq. (proxy_form)
proxies with [imputations `μ̂^{(−V_k)}`](hyp:μ1,μ0). -/
noncomputable def proxyErr (pt : ι → κ) (μ1 μ0 : κ → U → ℝ) : ℝ :=
  ∑ k, (prodDesign D).E (fun w =>
    (M.proxyForm (part pt k) (μ1 k) (μ0 k) w - intOut D (part pt k) (tauHat M.psi) w) ^ 2)

/-- [The heterogeneity term `H_{P,μ̂} = n⁻² ∑ₖ (∑_{i ∈ D_k} (τᵢ − τ̂ᵢ,₋ₖ))²`](goal) with
`τ̂ᵢ,₋ₖ = μ̂ᵢ₁^{(−V_k)} − μ̂ᵢ₀^{(−V_k)}`. -/
noncomputable def hetero (pt : ι → κ) (μ1 μ0 : κ → U → ℝ) : ℝ :=
  1 / (Fintype.card U : ℝ) ^ 2
    * ∑ k, (∑ i ∈ halo M.N (part pt k), (M.tau i - (μ1 k i - μ0 k i))) ^ 2

omit [Fintype U] [DecidableEq U] [Fintype κ] [DecidableEq κ] in
lemma psiHat_eq (μ1 μ0 : κ → U → ℝ) (k : κ) (i : U) :
    M.psiHat μ1 μ0 k i = fun w => ((M.Y1 i - μ1 k i) / M.p i) * M.T i w
      + (-((M.Y0 i - μ0 k i) / M.q i)) * M.C i w :=
  funext fun w => by unfold psiHat; ring

omit [Fintype U] [DecidableEq U] [Fintype κ] [DecidableEq κ] in
lemma dependsOn_psiHat (μ1 μ0 : κ → U → ℝ) (k : κ) (i : U) :
    DependsOn (M.N i) (M.psiHat μ1 μ0 k i) := by
  rw [dependsOn_iff]
  intro w w' hw
  have hT := (dependsOn_iff _ _).mp (M.depT i) w w' fun j hj => hw j (Finset.mem_union_left _ hj)
  have hC := (dependsOn_iff _ _).mp (M.depC i) w w' fun j hj => hw j (Finset.mem_union_right _ hj)
  simp only [psiHat, hT, hC]

omit [Fintype U] [DecidableEq U] [Fintype κ] [DecidableEq κ] in
lemma E_psiHat (μ1 μ0 : κ → U → ℝ) (k : κ) (i : U) :
    (prodDesign D).E (M.psiHat μ1 μ0 k i) = M.tau i - (μ1 k i - μ0 k i) := by
  rw [psiHat_eq, FiniteDesign.E_add, FiniteDesign.E_const_mul, FiniteDesign.E_const_mul]
  have hp := (M.p_pos' i).ne'
  have hq := (M.q_pos' i).ne'
  change (M.Y1 i - μ1 k i) / M.p i * M.p i + -((M.Y0 i - μ0 k i) / M.q i) * M.q i = _
  unfold tau
  field_simp
  ring

omit [Fintype U] [DecidableEq U] in
/-- [`Var Tᵢ + Var Cᵢ ≤ 1/2`](goal) for 0/1 indicators. -/
lemma Var_T_add_Var_C_le (i : U) :
    (prodDesign D).Var (M.T i) + (prodDesign D).Var (M.C i) ≤ 1 / 2 := by
  have hT : (prodDesign D).Var (M.T i) = M.p i - M.p i ^ 2 := by
    rw [FiniteDesign.Var_eq, (prodDesign D).E_congr (Y := M.T i) fun w => by
      rcases M.T01 i w with h | h <;> simp [h]]
    rfl
  have hC : (prodDesign D).Var (M.C i) = M.q i - M.q i ^ 2 := by
    rw [FiniteDesign.Var_eq, (prodDesign D).E_congr (Y := M.C i) fun w => by
      rcases M.C01 i w with h | h <;> simp [h]]
    rfl
  rw [hT, hC]
  nlinarith [sq_nonneg (M.p i - 1 / 2), sq_nonneg (M.q i - 1 / 2)]

/-- **Proposition 16 (proxy_error_prop).** For [the IPW estimator](hyp:M), proxies of eq.
(proxy_form) with [deterministic imputations `μ̂ᵢ,w^{(−V_k)}`](hyp:μ1,μ0) and [`|ψ̂ᵢₖ| ≤
C'`](hyp:hb), [`0 ≤ PE − H_{P,μ̂} ≤ ((C')² h_⋆/n²) ∑ᵢ (νᵢ − 1)`](goal). -/
theorem proxy_error_prop (pt : ι → κ) (μ1 μ0 : κ → U → ℝ) (C' : ℝ)
    (hb : ∀ k i w, |M.psiHat μ1 μ0 k i w| ≤ C') :
    0 ≤ M.proxyErr pt μ1 μ0 - M.hetero pt μ1 μ0 ∧
      M.proxyErr pt μ1 μ0 - M.hetero pt μ1 μ0
        ≤ C' ^ 2 * hStar M.N / (Fintype.card U : ℝ) ^ 2 * ∑ i, ((nu M.N pt i : ℝ) - 1) := by
  set n : ℝ := (Fintype.card U : ℝ) with hn
  set h : ℝ := (hStar M.N : ℝ)
  set P := prodDesign D
  -- `g_{i,k} = E[ψ̂ᵢₖ | W_{−V_k}]`
  set G : κ → U → (∀ i, α i) → ℝ := fun k i => intOut D (part pt k) (M.psiHat μ1 μ0 k i)
  set Dk : κ → Finset U := fun k => halo M.N (part pt k)
  set Sk : κ → (∀ i, α i) → ℝ := fun k w => ∑ i ∈ Dk k, G k i w
  -- step 1: the proxy minus the conditional expectation
  have hstep1 : ∀ k w, M.proxyForm (part pt k) (μ1 k) (μ0 k) w
      - intOut D (part pt k) (tauHat M.psi) w = -(1 / n) * Sk k w := by
    intro k w
    have key : ∑ i ∈ halo M.N (part pt k), (intOut D (part pt k) (M.T i) w / M.p i * μ1 k i
          - intOut D (part pt k) (M.C i) w / M.q i * μ0 k i)
        - ∑ i ∈ halo M.N (part pt k), (intOut D (part pt k) (M.T i) w / M.p i * M.Y1 i
          - intOut D (part pt k) (M.C i) w / M.q i * M.Y0 i)
        = -∑ i ∈ halo M.N (part pt k), G k i w := by
      simp only [G, M.psiHat_eq, intOut_lin]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [M.CE_form]
    unfold proxyForm
    rw [← hn]
    simp only [Sk, Dk]
    linear_combination (1 / n) * key
  -- step 2: `PE = H + n⁻² ∑ₖ Var(∑_{i ∈ D_k} g_{i,k})`
  have hEG : ∀ k i, P.E (G k i) = M.tau i - (μ1 k i - μ0 k i) := fun k i => by
    simp only [G, P]; rw [E_intOut, E_psiHat]
  have hPE : M.proxyErr pt μ1 μ0 = M.hetero pt μ1 μ0 + 1 / n ^ 2 * ∑ k, P.Var (Sk k) := by
    unfold proxyErr hetero
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [P.E_congr (Y := fun w => (1 / n) ^ 2 * Sk k w ^ 2) fun w => by rw [hstep1]; ring,
      FiniteDesign.E_const_mul, FD_E_sq_eq]
    have : P.E (Sk k) = ∑ i ∈ Dk k, (M.tau i - (μ1 k i - μ0 k i)) := by
      simp only [Sk]; rw [FiniteDesign.E_sum]
      exact Finset.sum_congr rfl fun i _ => hEG k i
    rw [this]; ring
  rw [hPE, add_sub_cancel_left]
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => FiniteDesign.Var_nonneg _ _), ?_⟩
  -- step 3: at most `h_⋆` units share a Hoeffding component
  have hstep3 : ∀ k, P.Var (Sk k) ≤ h * ∑ i ∈ Dk k, P.Var (G k i) := fun k =>
    Var_sum_le_hStar D M.N (G k) (fun i => dependsOn_intOut D (M.dependsOn_psiHat μ1 μ0 k i) _)
      (Dk k)
  -- step 4: `Var g_{i,k} ≤ 2 C'² (Var p̃ + Var q̃)`
  set pt' : κ → U → (∀ i, α i) → ℝ := fun k i => intOut D (part pt k) (M.T i)
  set qt' : κ → U → (∀ i, α i) → ℝ := fun k i => intOut D (part pt k) (M.C i)
  have hstep4 : ∀ k i, P.Var (G k i) ≤ 2 * C' ^ 2 * (P.Var (pt' k i) + P.Var (qt' k i)) := by
    intro k i
    set a := (M.Y1 i - μ1 k i) / M.p i
    set b := -((M.Y0 i - μ0 k i) / M.q i)
    have hG : G k i = fun w => a * pt' k i w + b * qt' k i w := by
      simp only [G, pt', qt', a, b]; rw [M.psiHat_eq, intOut_lin]
    have ha : |a| ≤ C' := by
      obtain ⟨w, hw⟩ := M.exists_T_eq_one i
      have hc : M.C i w = 0 := by have := M.TC i w; rwa [hw, one_mul] at this
      have := hb k i w
      simp only [psiHat_eq, hw, hc, mul_one, mul_zero, add_zero] at this
      exact this
    have hb' : |b| ≤ C' := by
      obtain ⟨w, hw⟩ := M.exists_C_eq_one i
      have ht : M.T i w = 0 := by have := M.TC i w; rwa [hw, mul_one] at this
      have := hb k i w
      simp only [psiHat_eq, hw, ht, mul_one, mul_zero, zero_add] at this
      exact this
    have ha2 : a ^ 2 ≤ C' ^ 2 := by nlinarith [sq_abs a, abs_nonneg a]
    have hb2 : b ^ 2 ≤ C' ^ 2 := by nlinarith [sq_abs b, abs_nonneg b]
    rw [hG]
    refine (ExperimentLib.Statistics.DesignBased.Var_linear_le P a b _ _).trans ?_
    nlinarith [FiniteDesign.Var_nonneg P (pt' k i), FiniteDesign.Var_nonneg P (qt' k i)]
  -- step 5: regroup by unit, `∑_{k : i ∈ D_k} Var p̃ ≤ (νᵢ − 1) Var Tᵢ`
  have hswap : ∑ k, ∑ i ∈ Dk k, (P.Var (pt' k i) + P.Var (qt' k i))
      = ∑ i, ∑ k ∈ Finset.univ.filter (fun k => ¬ Disjoint (M.N i) (part pt k)),
          (P.Var (pt' k i) + P.Var (qt' k i)) := by
    simp only [Dk, halo, Finset.sum_filter]
    exact Finset.sum_comm
  have hstep5 : ∀ i, ∑ k ∈ Finset.univ.filter (fun k => ¬ Disjoint (M.N i) (part pt k)),
      (P.Var (pt' k i) + P.Var (qt' k i)) ≤ ((nu M.N pt i : ℝ) - 1) * (1 / 2) := by
    intro i
    rw [Finset.sum_add_distrib]
    have h1 := sum_Var_intOut_le D M.N pt i (M.T i) ((M.depT i).mono Finset.subset_union_left)
    have h2 := sum_Var_intOut_le D M.N pt i (M.C i) ((M.depC i).mono Finset.subset_union_right)
    have hnu : (1 : ℝ) ≤ nu M.N pt i := by exact_mod_cast one_le_nu_cov M.N pt (M.N_nonempty i)
    have := M.Var_T_add_Var_C_le i
    simp only [pt', qt']
    nlinarith
  have hC2 : 0 ≤ C' ^ 2 := sq_nonneg _
  have hh : 0 ≤ h := Nat.cast_nonneg _
  calc 1 / n ^ 2 * ∑ k, P.Var (Sk k)
      ≤ 1 / n ^ 2 * ∑ k, h * ∑ i ∈ Dk k, 2 * C' ^ 2 * (P.Var (pt' k i) + P.Var (qt' k i)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => (hstep3 k).trans
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hstep4 k i) hh))
          (by positivity)
    _ = 1 / n ^ 2 * (h * (2 * C' ^ 2)) * ∑ i,
          ∑ k ∈ Finset.univ.filter (fun k => ¬ Disjoint (M.N i) (part pt k)),
            (P.Var (pt' k i) + P.Var (qt' k i)) := by
        rw [← hswap]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    _ ≤ 1 / n ^ 2 * (h * (2 * C' ^ 2)) * ∑ i, ((nu M.N pt i : ℝ) - 1) * (1 / 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hstep5 i) (by positivity)
    _ = C' ^ 2 * h / n ^ 2 * ∑ i, ((nu M.N pt i : ℝ) - 1) := by
        rw [← Finset.sum_mul]; ring

end IPW

end IPWSetting

/-! ### The literal Proposition 15 fails for general local statistics with `Nᵢ = ∅` -/

section Counterexample

/-- The one-point design. -/
noncomputable def cxCovD : ∀ _ : Unit, FiniteDesign Unit := fun _ =>
  { p := fun _ => 1, p_nonneg := fun _ => zero_le_one, p_sum := by simp }

/-- Exposure sets: unit `0` reads the one coordinate, unit `1` reads nothing. -/
def cxCovN : Fin 2 → Finset Unit := fun i => if i = 0 then {()} else ∅

/-- Unit statistics: `ψ₀ = 0`, `ψ₁ = 1` (both constant). -/
def cxCovψ : Fin 2 → (∀ _ : Unit, Unit) → ℝ := fun i _ => if i = 0 then 0 else 1

/-- The one-part partition. -/
def cxCovPt : Unit → Unit := fun _ => ()

/-- **Proposition 15 as printed fails for general bounded local statistics.** With two units,
[`N₀ = {j}`, `N₁ = ∅`, `ψ₀ = 0`, `ψ₁ = 1` and one part, every hypothesis holds (`ψᵢ` depends on
`W_{Nᵢ}`, `|ψᵢ| ≤ 1`), but the bound `(C² h_⋆/n²) ∑ᵢ (νᵢ − 1) = −1/4` lies below `UB − Var τ̂ ≥
0`](goal). The IPW setting rules this out (`IPW.N_nonempty`). -/
theorem oracle_bias_literal_false :
    (∀ i, DependsOn (cxCovN i) (cxCovψ i)) ∧ (∀ i w, |cxCovψ i w| ≤ 1) ∧
      (1 : ℝ) ^ 2 * hStar cxCovN / (Fintype.card (Fin 2) : ℝ) ^ 2 * ∑ i,
      ((nu cxCovN cxCovPt i : ℝ) - 1)
        < oracleUB cxCovD cxCovPt (tauHat cxCovψ) - (prodDesign cxCovD).Var (tauHat cxCovψ) := by
  have hdep : ∀ i, DependsOn (cxCovN i) (cxCovψ i) := fun i => by
    rw [dependsOn_iff]; intro w w' _; rfl
  refine ⟨hdep, fun i w => by unfold cxCovψ; split_ifs <;> simp, ?_⟩
  have h0 := (oracle_bias_trunc cxCovD cxCovN cxCovPt cxCovψ hdep 1 (fun i w => by
    unfold cxCovψ; split_ifs <;> simp)).1
  have hh : hStar cxCovN = 1 := by decide
  have hn0 : nu cxCovN cxCovPt 0 = 1 := by decide
  have hn1 : nu cxCovN cxCovPt 1 = 0 := by decide
  rw [Fin.sum_univ_two, hn0, hn1, hh]
  norm_num
  linarith

end Counterexample

end NeymanJackknife
end ExperimentLib
