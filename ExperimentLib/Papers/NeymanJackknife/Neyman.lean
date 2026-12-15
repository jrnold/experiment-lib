/-
Park & Wager (arXiv:2604.24017v2), Proposition 9 (`Neyman_connection`), the remark after
Proposition S3, and Proposition S3 (`linear`): the Neyman Jackknife in Neyman's SUTVA setting.
Numbering is v2's.

`n` units, the CRD `crd K hK` with `n₁ = K` treated and `n₀ = n − K` controls, potential outcomes
`a` (treated) and `b` (control); the observed outcome is `yObs a b w i`.

* Prop 9: `dimSUTVA` (difference in means), `proxySUTVA` (the drop-and-recompute proxy, eq.
  (proxy_SUTVA)) and `proxySUTVA_computable`; `neyman_connection` (`V̂ = α Ŝ²_T/n₁ + β Ŝ²_C/n₀` on
  the support, with `V̂` the Neyman Jackknife of `crdRule` at Prop 7's `s_eff`),
  `neyman_connection_prop` (`s₁ : s₀ = n₁ : n₀` gives `V̂ = n/(n − s₁ − s₀) V̂_Neyman`).
* The remark after Prop S3: `remark_factor` (`p₀/α + p₁/β = 1 − s_eff/n`), `sEffCRD_lt`
  (`s_eff < n`), `neyman_prop_corrected` (`(1 − s_eff/n) V̂ = V̂_Neyman` in the proportional case).
* Prop S3: `vHatAB` (`V̂(a, b) = a Ŝ²_T/n₁ + b Ŝ²_C/n₀`), `ConservativeAB`, `DominatesAB`,
  `AdmissibleAB`; (i) `linear_conservative_iff`, (ii) `linear_admissible_iff`; the corollary
  `corrected_nj_admissible` (`(1 − s_eff/n) V̂` is admissible).

Prop 7's `s_eff` is used at the paper's value `sEffCRD`; that it equals `m λ` is only proved as an
upper bound (`CRD.lean`).
-/
module

public import ExperimentLib.Papers.NeymanJackknife.CRD
public import Causalean.Experimentation.TwoStageInterference.VarianceConservative
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open Causalean.Experimentation.TwoStageInterference
  (crd crd_mean crd_pair crd_supp tauHat Var_tauHat_CRD E_ShatTreated E_ShatControl)

namespace ExperimentLib
namespace NeymanJackknife

/-! ### Sums over subsets of a fixed size -/

section Sums

variable {α : Type*} [DecidableEq α]

lemma sum_eq_sum_ite_of_subset {A s : Finset α} (h : A ⊆ s) (x : α → ℝ) :
    ∑ i ∈ A, x i = ∑ i ∈ s, if i ∈ A then x i else 0 := by
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr h]

/-- [`∑_{A ⊆ s, |A| = k} ∑_{i ∈ A} x_i = C(|s| − 1, k − 1) ∑_{i ∈ s} x_i`](goal) for [`k ≥
1`](hyp:hk). -/
lemma sum_powersetCard_sum (s : Finset α) {k : ℕ} (hk : 1 ≤ k) (x : α → ℝ) :
    ∑ A ∈ s.powersetCard k, ∑ i ∈ A, x i
      = ((s.card - 1).choose (k - 1) : ℝ) * ∑ i ∈ s, x i := by
  rw [sum_congr rfl fun A hA => sum_eq_sum_ite_of_subset (mem_powersetCard.mp hA).1 x,
    Finset.sum_comm, Finset.mul_sum]
  exact sum_congr rfl fun i hi => by rw [sum_powersetCard_ite_mem s hi hk]

/-- [`#{A ⊆ s : |A| = k, i, j ∈ A} = C(|s| − 1, k − 1) − C(|s| − 2, k − 1)`](goal) for [distinct
`i, j ∈ s`](hyp:hi,hj,hij) and [`1 ≤ k < |s|`](hyp:hk,hks). -/
lemma card_powersetCard_mem_pair (s : Finset α) {i j : α} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    {k : ℕ} (hk : 1 ≤ k) (hks : k < s.card) :
    (((s.powersetCard k).filter (fun A => i ∈ A ∧ j ∈ A)).card : ℝ)
      = ((s.card - 1).choose (k - 1) : ℝ) - ((s.card - 2).choose (k - 1) : ℝ) := by
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · obtain rfl : k = 1 := by omega
    have h0 : (s.powersetCard 1).filter (fun A => i ∈ A ∧ j ∈ A) = ∅ := by
      refine Finset.filter_false_of_mem fun A hA hAij => ?_
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (mem_powersetCard.mp hA).2
      exact hij ((mem_singleton.mp hAij.1).trans (mem_singleton.mp hAij.2).symm)
    rw [h0]
    simp
  · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    rw [card_powersetCard_filter_mem_pair s i j hi hj hij k, card_powersetCard,
      card_erase_of_mem (mem_erase.mpr ⟨hij.symm, hj⟩), card_erase_of_mem hi,
      show k + 2 - 1 = k + 1 by omega, show s.card - 1 - 1 = s.card - 2 by omega,
      show s.card - 1 = (s.card - 2) + 1 by omega, Nat.choose_succ_succ']
    push_cast
    ring

/-- **The sum of squared subset sums.** If [`∑_{i ∈ s} x_i = 0`](hyp:hx) and [`1 ≤ k <
|s|`](hyp:hk,hks), then [`∑_{A ⊆ s, |A| = k} (∑_{i ∈ A} x_i)² = C(|s| − 2, k − 1) ∑_{i ∈ s}
x_i²`](goal). -/
lemma sum_powersetCard_sq (s : Finset α) {k : ℕ} (hk : 1 ≤ k) (hks : k < s.card) (x : α → ℝ)
    (hx : ∑ i ∈ s, x i = 0) :
    ∑ A ∈ s.powersetCard k, (∑ i ∈ A, x i) ^ 2
      = ((s.card - 2).choose (k - 1) : ℝ) * ∑ i ∈ s, x i ^ 2 := by
  have h1 : ∀ A ∈ s.powersetCard k, (∑ i ∈ A, x i) ^ 2
      = ∑ i ∈ s, ∑ j ∈ s, if i ∈ A ∧ j ∈ A then x i * x j else 0 := by
    intro A hA
    rw [sum_eq_sum_ite_of_subset (mem_powersetCard.mp hA).1 x, sq, Finset.sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> simp [hi, hj]
  rw [sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm]
  have h3 : ∀ j ∈ s, ∑ A ∈ s.powersetCard k, (if i ∈ A ∧ j ∈ A then x i * x j else 0)
      = (((s.powersetCard k).filter (fun A => i ∈ A ∧ j ∈ A)).card : ℝ) * (x i * x j) := by
    intro j _
    rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]
  rw [sum_congr rfl h3, ← Finset.add_sum_erase s _ hi]
  have hii : (((s.powersetCard k).filter (fun A => i ∈ A ∧ i ∈ A)).card : ℝ)
      = ((s.card - 1).choose (k - 1) : ℝ) := by
    simp only [and_self]
    exact_mod_cast card_powersetCard_mem s hi hk
  have hij : ∀ j ∈ s.erase i, (((s.powersetCard k).filter (fun A => i ∈ A ∧ j ∈ A)).card : ℝ)
      * (x i * x j) = (((s.card - 1).choose (k - 1) : ℝ) - ((s.card - 2).choose (k - 1) : ℝ))
        * x i * x j := by
    intro j hj
    obtain ⟨hji, hjs⟩ := mem_erase.mp hj
    rw [card_powersetCard_mem_pair s hi hjs (Ne.symm hji) hk hks]
    ring
  have herase : ∑ j ∈ s.erase i, x j = -x i := by
    have := Finset.add_sum_erase s x hi
    rw [hx] at this
    linarith
  rw [hii, sum_congr rfl hij, ← Finset.mul_sum, herase]
  ring

/-- `∑_A ∑_B (X_A/p − Z_B/q)²` expanded. -/
lemma sum_sum_sq_sub {β γ : Type*} (S : Finset β) (S' : Finset γ) (X : β → ℝ) (Z : γ → ℝ)
    (p q : ℝ) :
    ∑ A ∈ S, ∑ B ∈ S', (X A / p - Z B / q) ^ 2
      = (S'.card : ℝ) * (∑ A ∈ S, X A ^ 2) / p ^ 2 + (S.card : ℝ) * (∑ B ∈ S', Z B ^ 2) / q ^ 2
        - 2 * (∑ A ∈ S, X A) * (∑ B ∈ S', Z B) / (p * q) := by
  calc ∑ A ∈ S, ∑ B ∈ S', (X A / p - Z B / q) ^ 2
      = ∑ A ∈ S, ∑ B ∈ S', (X A ^ 2 / p ^ 2 + Z B ^ 2 / q ^ 2 + (-2 / (p * q)) * (X A * Z B)) :=
        sum_congr rfl fun A _ => sum_congr rfl fun B _ => by ring
    _ = ∑ A ∈ S, ∑ B ∈ S', X A ^ 2 / p ^ 2 + ∑ A ∈ S, ∑ B ∈ S', Z B ^ 2 / q ^ 2
          + (-2 / (p * q)) * ∑ A ∈ S, ∑ B ∈ S', X A * Z B := by
        rw [Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun A _ => ?_
        rw [Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    _ = _ := by
        have e1 : ∑ A ∈ S, ∑ B ∈ S', X A ^ 2 / p ^ 2
            = (S'.card : ℝ) * (∑ A ∈ S, X A ^ 2) / p ^ 2 := by
          rw [Finset.mul_sum, Finset.sum_div]
          exact sum_congr rfl fun A _ => by rw [sum_const, nsmul_eq_mul]; ring
        have e2 : ∑ A ∈ S, ∑ B ∈ S', Z B ^ 2 / q ^ 2
            = (S.card : ℝ) * (∑ B ∈ S', Z B ^ 2) / q ^ 2 := by
          rw [sum_const, nsmul_eq_mul, mul_div_assoc, Finset.sum_div]
        rw [e1, e2, ← Finset.sum_mul_sum]
        ring

end Sums

/-- [`(C(N − 2, s − 1)) (N − 1) = C(N − 1, s − 1) (N − s)`](goal) for [`1 ≤ s < N`](hyp:hs,hsN). -/
lemma choose_sub_two_mul {N s : ℕ} (hs : 1 ≤ s) (hsN : s < N) :
    ((N - 2).choose (s - 1) : ℝ) * ((N : ℝ) - 1)
      = ((N - 1).choose (s - 1) : ℝ) * ((N : ℝ) - s) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have ht : t ≤ M + 1 := by omega
  have h' : (M.choose t : ℝ) * ((M + 1 : ℕ) : ℝ)
      = ((M + 1).choose t : ℝ) * ((M + 1 - t : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_mul_succ_eq M t
  rw [Nat.cast_sub ht] at h'
  simp only [show M + 2 - 2 = M by omega, show M + 2 - 1 = M + 1 by omega, Nat.add_sub_cancel]
  push_cast at h' ⊢
  linear_combination h'

/-- [`E[X/c] = E[X]/c`](goal). -/
lemma E_div_const {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (X : Ω → ℝ) (c : ℝ) :
    D.E (fun z => X z / c) = D.E X / c := by
  unfold FiniteDesign.E
  rw [Finset.sum_div]
  exact sum_congr rfl fun z _ => by ring

/-- [`Var(−X) = Var X`](goal). -/
lemma Var_neg {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (X : Ω → ℝ) :
    D.Var (fun z => -X z) = D.Var X := by
  unfold FiniteDesign.Var
  rw [FiniteDesign.E_neg]
  exact D.E_congr fun z => by ring

/-! ### Neyman's setting under SUTVA -/

section Neyman

variable {n : ℕ}

/-- [The observed outcome under SUTVA](goal): `Y_i = a_i` if [unit `i` is treated](hyp:w), else
`b_i`, for [potential outcomes `a`, `b`](hyp:a,b). -/
def yObs (a b : Fin n → ℝ) (w : Fin n → Bool) (i : Fin n) : ℝ := if w i = true then a i else b i

/-- [The difference in means](goal) `τ̂ = n₁⁻¹ ∑_{T} Y_i − n₀⁻¹ ∑_{C} Y_i` with [`n₁ = K`](hyp:K),
`n₀ = n − K`. -/
noncomputable def dimSUTVA (K : ℕ) (a b : Fin n → ℝ) (w : Fin n → Bool) : ℝ :=
  (∑ i ∈ treatedSet w, yObs a b w i) / K - (∑ i ∈ (treatedSet w)ᶜ, yObs a b w i) / ((n : ℝ) - K)

/-- [The drop-and-recompute proxy](goal), eq. (proxy_SUTVA): `f^{(−S)} = (n₁ − s₁)⁻¹ ∑_{T ∖ S} Y_i
− (n₀ − s₀)⁻¹ ∑_{C ∖ S} Y_i` for [`s₁`, `s₀`](hyp:s₁,s₀). With `S = A ⊔ B`, `T ∖ S = T ∖ A` and
`C ∖ S = C ∖ B`. -/
noncomputable def proxySUTVA (K s₁ s₀ : ℕ) (a b : Fin n → ℝ) (S : Finset (Fin n))
    (w : Fin n → Bool) : ℝ :=
  (∑ i ∈ treatedSet w \ S, yObs a b w i) / ((K : ℝ) - s₁)
    - (∑ i ∈ (treatedSet w)ᶜ \ S, yObs a b w i) / ((n : ℝ) - K - s₀)

/-- [The drop-and-recompute proxy is computable](goal): it reads `w` only off `S`. -/
theorem proxySUTVA_computable (K s₁ s₀ : ℕ) (a b : Fin n → ℝ) :
    Computable (proxySUTVA K s₁ s₀ a b) := by
  intro S w w' h
  have hT : treatedSet w \ S = treatedSet w' \ S := by
    ext i
    simp only [mem_sdiff, mem_treatedSet]
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi, h i hi]
  have hC : (treatedSet w)ᶜ \ S = (treatedSet w')ᶜ \ S := by
    ext i
    simp only [mem_sdiff, mem_compl, mem_treatedSet]
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi, h i hi]
  have hy : ∀ i, i ∉ S → yObs a b w i = yObs a b w' i := fun i hi => by
    unfold yObs; rw [h i hi]
  have e1 : ∑ i ∈ treatedSet w' \ S, yObs a b w i = ∑ i ∈ treatedSet w' \ S, yObs a b w' i :=
    sum_congr rfl fun i hi => hy i (mem_sdiff.mp hi).2
  have e2 : ∑ i ∈ (treatedSet w')ᶜ \ S, yObs a b w i
      = ∑ i ∈ (treatedSet w')ᶜ \ S, yObs a b w' i :=
    sum_congr rfl fun i hi => hy i (mem_sdiff.mp hi).2
  unfold proxySUTVA
  rw [hT, hC, e1, e2]

lemma yObs_of_mem {a b : Fin n → ℝ} {w : Fin n → Bool} {i : Fin n} (hi : i ∈ treatedSet w) :
    yObs a b w i = a i := by
  unfold yObs
  simp only [mem_treatedSet.mp hi, ite_true]

lemma yObs_of_mem_compl {a b : Fin n → ℝ} {w : Fin n → Bool} {i : Fin n}
    (hi : i ∈ (treatedSet w)ᶜ) : yObs a b w i = b i := by
  have h' : ¬ w i = true := fun h => mem_compl.mp hi (mem_treatedSet.mpr h)
  simp [yObs, h']

/-- [`f(W) − f^{(−A ⊔ B)} = X_A/(n₁ − s₁) − Z_B/(n₀ − s₀)`](goal) with `X_A = ∑_{i ∈ A}(a_i −
ā_T)`, `Z_B = ∑_{i ∈ B}(b_i − b̄_C)`, for [`A ⊆ T`, `|A| = s₁`](hyp:hA) and [`B ⊆ C`, `|B| =
s₀`](hyp:hB). -/
lemma dimSUTVA_sub_proxySUTVA (K s₁ s₀ : ℕ) (a b : Fin n → ℝ) (w : Fin n → Bool)
    {A B : Finset (Fin n)} (hA : A ∈ (treatedSet w).powersetCard s₁)
    (hB : B ∈ (treatedSet w)ᶜ.powersetCard s₀) (hs1K : (s₁ : ℝ) < K)
    (hs0n : (s₀ : ℝ) < (n : ℝ) - K) :
    dimSUTVA K a b w - proxySUTVA K s₁ s₀ a b (A ∪ B) w
      = (∑ i ∈ A, (a i - (∑ i ∈ treatedSet w, a i) / K)) / ((K : ℝ) - s₁)
        - (∑ i ∈ B, (b i - (∑ i ∈ (treatedSet w)ᶜ, b i) / ((n : ℝ) - K)))
          / ((n : ℝ) - K - s₀) := by
  obtain ⟨hAT, hAc⟩ := mem_powersetCard.mp hA
  obtain ⟨hBC, hBc⟩ := mem_powersetCard.mp hB
  have hTd : treatedSet w \ (A ∪ B) = treatedSet w \ A := by
    ext i
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 (Or.inl h)⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h.elim h2 fun hb => mem_compl.mp (hBC hb) h1⟩
  have hCd : (treatedSet w)ᶜ \ (A ∪ B) = (treatedSet w)ᶜ \ B := by
    ext i
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 (Or.inr h)⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h.elim (fun ha => mem_compl.mp h1 (hAT ha)) h2⟩
  have s1 : ∑ i ∈ treatedSet w, yObs a b w i = ∑ i ∈ treatedSet w, a i :=
    sum_congr rfl fun i hi => yObs_of_mem hi
  have s2 : ∑ i ∈ (treatedSet w)ᶜ, yObs a b w i = ∑ i ∈ (treatedSet w)ᶜ, b i :=
    sum_congr rfl fun i hi => yObs_of_mem_compl hi
  have s3 : ∑ i ∈ treatedSet w \ A, yObs a b w i = ∑ i ∈ treatedSet w, a i - ∑ i ∈ A, a i := by
    have e : ∑ i ∈ treatedSet w \ A, yObs a b w i = ∑ i ∈ treatedSet w \ A, a i :=
      sum_congr rfl fun i hi => yObs_of_mem (mem_sdiff.mp hi).1
    have := Finset.sum_sdiff hAT (f := a)
    rw [e]
    linarith
  have s4 : ∑ i ∈ (treatedSet w)ᶜ \ B, yObs a b w i
      = ∑ i ∈ (treatedSet w)ᶜ, b i - ∑ i ∈ B, b i := by
    have e : ∑ i ∈ (treatedSet w)ᶜ \ B, yObs a b w i = ∑ i ∈ (treatedSet w)ᶜ \ B, b i :=
      sum_congr rfl fun i hi => yObs_of_mem_compl (mem_sdiff.mp hi).1
    have := Finset.sum_sdiff hBC (f := b)
    rw [e]
    linarith
  have s5 : ∑ i ∈ A, (a i - (∑ i ∈ treatedSet w, a i) / K)
      = ∑ i ∈ A, a i - s₁ * ((∑ i ∈ treatedSet w, a i) / K) := by
    rw [sum_sub_distrib, sum_const, hAc, nsmul_eq_mul]
  have s6 : ∑ i ∈ B, (b i - (∑ i ∈ (treatedSet w)ᶜ, b i) / ((n : ℝ) - K))
      = ∑ i ∈ B, b i - s₀ * ((∑ i ∈ (treatedSet w)ᶜ, b i) / ((n : ℝ) - K)) := by
    rw [sum_sub_distrib, sum_const, hBc, nsmul_eq_mul]
  have hs0 : (0 : ℝ) ≤ s₀ := Nat.cast_nonneg s₀
  have hs1 : (0 : ℝ) ≤ s₁ := Nat.cast_nonneg s₁
  have d1 : (K : ℝ) - s₁ ≠ 0 := by linarith
  have d2 : (n : ℝ) - K - s₀ ≠ 0 := by linarith
  have d3 : (n : ℝ) - K ≠ 0 := by linarith
  have d4 : (K : ℝ) ≠ 0 := by linarith
  unfold dimSUTVA proxySUTVA
  rw [hTd, hCd, s1, s2, s3, s4, s5, s6]
  field_simp
  ring

/-- `∑_j T_j(w) h_j = ∑_{j ∈ T(w)} h_j`. -/
lemma sum_T_mul (w : Fin n → Bool) (h : Fin n → ℝ) :
    ∑ j, Causalean.Experimentation.DesignBased.T j w * h j = ∑ j ∈ treatedSet w, h j := by
  rw [treatedSet, Finset.sum_filter]
  refine sum_congr rfl fun j _ => ?_
  unfold Causalean.Experimentation.DesignBased.T FiniteDesign.ind
  split_ifs <;> ring

/-- `∑_j (1 − T_j(w)) h_j = ∑_{j ∈ C(w)} h_j`. -/
lemma sum_one_sub_T_mul (w : Fin n → Bool) (h : Fin n → ℝ) :
    ∑ j, (1 - Causalean.Experimentation.DesignBased.T j w) * h j = ∑ j ∈ (treatedSet w)ᶜ, h j := by
  rw [treatedSet, Finset.compl_filter, Finset.sum_filter]
  refine sum_congr rfl fun j _ => ?_
  unfold Causalean.Experimentation.DesignBased.T FiniteDesign.ind
  split_ifs <;> simp_all

lemma shatTreated_eq (K : ℕ) (a : Fin n → ℝ) (w : Fin n → Bool) :
    ShatTreated K a w
      = (∑ i ∈ treatedSet w, (a i - (∑ i ∈ treatedSet w, a i) / K) ^ 2) / ((K : ℝ) - 1) := by
  unfold ShatTreated obsMeanTreated
  rw [sum_T_mul, sum_T_mul]

lemma shatControl_eq (K : ℕ) (b : Fin n → ℝ) (w : Fin n → Bool) :
    ShatControl K b w
      = (∑ i ∈ (treatedSet w)ᶜ, (b i - (∑ i ∈ (treatedSet w)ᶜ, b i) / ((n : ℝ) - K)) ^ 2)
        / ((n : ℝ) - K - 1) := by
  unfold ShatControl obsMeanControl
  rw [sum_one_sub_T_mul, sum_one_sub_T_mul]

/-- [`α = ((s₁ + s₀)/s₀) (n₀/n) (n₁/(n₁ − s₁))`](goal) (Prop 9). -/
noncomputable def alphaNJ (n n₁ n₀ s₁ s₀ : ℝ) : ℝ := (s₁ + s₀) / s₀ * (n₀ / n) * (n₁ / (n₁ - s₁))

/-- [`β = ((s₁ + s₀)/s₁) (n₁/n) (n₀/(n₀ − s₀))`](goal) (Prop 9). -/
noncomputable def betaNJ (n n₁ n₀ s₁ s₀ : ℝ) : ℝ := (s₁ + s₀) / s₁ * (n₁ / n) * (n₀ / (n₀ - s₀))

/-- **Prop 9.** Under SUTVA and [the CRD](hyp:hK), with [`1 ≤ s₁ < n₁`](hyp:h1,hs₁) and [`1 ≤ s₀ <
n₀`](hyp:h0,hs₀), for [every assignment in the support](hyp:hw), [the Neyman Jackknife of eq.
(crd_est) with the drop-and-recompute proxy is `V̂ = α Ŝ²_T/n₁ + β Ŝ²_C/n₀`](goal), `Ŝ²_T`, `Ŝ²_C`
the within-arm sample variances. -/
theorem neyman_connection {K : ℕ} (hK : K ≤ n) (s₁ s₀ : ℕ) (h1 : 1 ≤ s₁) (hs₁ : s₁ < K)
    (h0 : 1 ≤ s₀) (hs₀ : s₀ < n - K) (a b : Fin n → ℝ) (w : Fin n → Bool)
    (hw : (crd K hK).p w ≠ 0) :
    njVar (crdRule K hK s₁ s₀ hs₁.le hs₀.le) (sEffCRD n K (n - K : ℕ) s₁ s₀)
        (dimSUTVA K a b) (proxySUTVA K s₁ s₀ a b) w
      = alphaNJ n K ((n : ℝ) - K) s₁ s₀ * (ShatTreated K a w / K)
        + betaNJ n K ((n : ℝ) - K) s₁ s₀ * (ShatControl K b w / ((n : ℝ) - K)) := by
  have hT := card_treatedSet_of_p K hK w hw
  have hC := card_compl_treatedSet_of_p K hK w hw
  have hn0' : ((n - K : ℕ) : ℝ) = (n : ℝ) - K := Nat.cast_sub hK
  have hs1 : (0 : ℝ) < s₁ := by exact_mod_cast h1
  have hs0 : (0 : ℝ) < s₀ := by exact_mod_cast h0
  have hs1K : (s₁ : ℝ) < K := by exact_mod_cast hs₁
  have hs0n : (s₀ : ℝ) < (n : ℝ) - K := by rw [← hn0']; exact_mod_cast hs₀
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast (show 2 ≤ K by omega)
  have hn02 : (2 : ℝ) ≤ (n : ℝ) - K := by
    rw [← hn0']; exact_mod_cast (show 2 ≤ n - K by omega)
  have hnpos : (0 : ℝ) < n := by linarith
  -- the centred sums vanish
  have hxa : ∑ i ∈ treatedSet w, (a i - (∑ i ∈ treatedSet w, a i) / K) = 0 := by
    rw [sum_sub_distrib, sum_const, hT, nsmul_eq_mul, mul_div_assoc',
      mul_div_cancel_left₀ _ (by linarith : (K : ℝ) ≠ 0), sub_self]
  have hyb : ∑ i ∈ (treatedSet w)ᶜ, (b i - (∑ i ∈ (treatedSet w)ᶜ, b i) / ((n : ℝ) - K)) = 0 := by
    rw [sum_sub_distrib, sum_const, hC, nsmul_eq_mul, hn0', mul_div_assoc',
      mul_div_cancel_left₀ _ (by linarith : (n : ℝ) - K ≠ 0), sub_self]
  rw [njVar_crdRule s₁ s₀ h1 hs₁.le h0 hs₀.le]
  have hin : ∀ A ∈ (treatedSet w).powersetCard s₁, ∀ B ∈ (treatedSet w)ᶜ.powersetCard s₀,
      (dimSUTVA K a b w - proxySUTVA K s₁ s₀ a b (A ∪ B) w) ^ 2
        = ((∑ i ∈ A, (a i - (∑ i ∈ treatedSet w, a i) / K)) / ((K : ℝ) - s₁)
          - (∑ i ∈ B, (b i - (∑ i ∈ (treatedSet w)ᶜ, b i) / ((n : ℝ) - K)))
            / ((n : ℝ) - K - s₀)) ^ 2 := by
    intro A hA B hB
    rw [dimSUTVA_sub_proxySUTVA K s₁ s₀ a b w hA hB hs1K hs0n]
  rw [sum_congr rfl fun A hA => sum_congr rfl fun B hB => hin A hA B hB, sum_sum_sq_sub,
    sum_powersetCard_sum _ h1, hxa,
    sum_powersetCard_sq _ h1 (by rw [hT]; exact hs₁) _ hxa,
    sum_powersetCard_sq _ h0 (by rw [hC]; exact hs₀) _ hyb,
    card_powersetCard, card_powersetCard, hT, hC, shatTreated_eq, shatControl_eq]
  -- binomial identities
  have eK := choose_mul_eq h1 (show 1 ≤ K by omega)
  have eN := choose_mul_eq h0 (show 1 ≤ n - K by omega)
  have fK := choose_sub_two_mul h1 hs₁
  have fN := choose_sub_two_mul h0 hs₀
  rw [hn0'] at eN fN
  have pK : (0 : ℝ) < ((K - 1).choose (s₁ - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have pN : (0 : ℝ) < ((n - K - 1).choose (s₀ - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have cK : (K.choose s₁ : ℝ) = K * (K - 1).choose (s₁ - 1) / s₁ := by
    rw [eq_div_iff hs1.ne', mul_comm]; exact eK
  have cN : ((n - K).choose s₀ : ℝ) = ((n : ℝ) - K) * (n - K - 1).choose (s₀ - 1) / s₀ := by
    rw [eq_div_iff hs0.ne', mul_comm]; exact eN
  have dK : ((K - 2).choose (s₁ - 1) : ℝ) = (K - 1).choose (s₁ - 1) * ((K : ℝ) - s₁) / (K - 1) := by
    rw [eq_div_iff (by linarith)]; exact fK
  have dN : ((n - K - 2).choose (s₀ - 1) : ℝ)
      = (n - K - 1).choose (s₀ - 1) * ((n : ℝ) - K - s₀) / ((n : ℝ) - K - 1) := by
    rw [eq_div_iff (by linarith)]; exact fN
  rw [cK, cN, dK, dN]
  generalize ((K - 1).choose (s₁ - 1) : ℝ) = cA at pK ⊢
  generalize ((n - K - 1).choose (s₀ - 1) : ℝ) = cB at pN ⊢
  generalize ∑ i ∈ treatedSet w, (a i - (∑ i ∈ treatedSet w, a i) / K) ^ 2 = SA
  generalize ∑ i ∈ (treatedSet w)ᶜ, (b i - (∑ i ∈ (treatedSet w)ᶜ, b i) / ((n : ℝ) - K)) ^ 2 = SB
  have d1 : (K : ℝ) - s₁ ≠ 0 := by linarith
  have d2 : (n : ℝ) - K - s₀ ≠ 0 := by linarith
  have d3 : (n : ℝ) - K ≠ 0 := by linarith
  have d4 : (K : ℝ) - 1 ≠ 0 := by linarith
  have d5 : (n : ℝ) - K - 1 ≠ 0 := by linarith
  unfold alphaNJ betaNJ
  field_simp
  ring

/-- **Prop 9, the proportional case.** Under the hypotheses of `neyman_connection`, if [`s₁ : s₀ =
n₁ : n₀`](hyp:hprop) then [`V̂ = n/(n − s₁ − s₀) · V̂_Neyman`](goal), `V̂_Neyman = Ŝ²_T/n₁ +
Ŝ²_C/n₀`. -/
theorem neyman_connection_prop {K : ℕ} (hK : K ≤ n) (s₁ s₀ : ℕ) (h1 : 1 ≤ s₁) (hs₁ : s₁ < K)
    (h0 : 1 ≤ s₀) (hs₀ : s₀ < n - K) (hprop : (s₁ : ℝ) * ((n : ℝ) - K) = s₀ * K)
    (a b : Fin n → ℝ) (w : Fin n → Bool) (hw : (crd K hK).p w ≠ 0) :
    njVar (crdRule K hK s₁ s₀ hs₁.le hs₀.le) (sEffCRD n K (n - K : ℕ) s₁ s₀)
        (dimSUTVA K a b) (proxySUTVA K s₁ s₀ a b) w
      = (n : ℝ) / (n - s₁ - s₀) * varHat K a b w := by
  rw [neyman_connection hK s₁ s₀ h1 hs₁ h0 hs₀ a b w hw]
  have hn0' : ((n - K : ℕ) : ℝ) = (n : ℝ) - K := Nat.cast_sub hK
  have hs1 : (0 : ℝ) < s₁ := by exact_mod_cast h1
  have hs0 : (0 : ℝ) < s₀ := by exact_mod_cast h0
  have hs1K : (s₁ : ℝ) < K := by exact_mod_cast hs₁
  have hs0n : (s₀ : ℝ) < (n : ℝ) - K := by rw [← hn0']; exact_mod_cast hs₀
  have hnpos : (0 : ℝ) < n := by linarith
  have hd : (0 : ℝ) < n - s₁ - s₀ := by linarith
  have hα : alphaNJ n K ((n : ℝ) - K) s₁ s₀ = n / (n - s₁ - s₀) := by
    unfold alphaNJ
    rw [div_mul_div_comm, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hs0.ne' hnpos.ne') (sub_pos.mpr hs1K).ne') hd.ne']
    linear_combination (K * (n - s₁) + ((n : ℝ) - K) * s₀) * hprop
  have hβ : betaNJ n K ((n : ℝ) - K) s₁ s₀ = n / (n - s₁ - s₀) := by
    unfold betaNJ
    rw [div_mul_div_comm, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hs1.ne' hnpos.ne') (sub_pos.mpr hs0n).ne') hd.ne']
    linear_combination (-(((n : ℝ) - K) * (n - s₀) + K * s₁)) * hprop
  rw [hα, hβ]
  unfold varHat
  ring

/-! ### The remark after Proposition S3 -/

/-- **The remark after Prop S3.** For [`m = n₁ + n₀`](hyp:hm), [`0 < s₁ < n₁`](hyp:hs1,hs1') and
[`0 < s₀ < n₀`](hyp:hs0,hs0'), [`p₀/α + p₁/β = 1 − s_eff/m`](goal) with `p₀ = n₀/m`, `p₁ = n₁/m`
and Prop 7's `s_eff`. -/
theorem remark_factor {m n₁ n₀ s₁ s₀ : ℝ} (hm : m = n₁ + n₀) (hs1 : 0 < s₁) (hs1' : s₁ < n₁)
    (hs0 : 0 < s₀) (hs0' : s₀ < n₀) :
    n₀ / m / alphaNJ m n₁ n₀ s₁ s₀ + n₁ / m / betaNJ m n₁ n₀ s₁ s₀
      = 1 - sEffCRD m n₁ n₀ s₁ s₀ / m := by
  subst hm
  have h1 : 0 < n₁ := by linarith
  have h0 : 0 < n₀ := by linarith
  have d1 : n₁ - s₁ ≠ 0 := by linarith
  have d0 : n₀ - s₀ ≠ 0 := by linarith
  unfold alphaNJ betaNJ sEffCRD
  field_simp
  ring

/-- [`s_eff < m`](goal) under [the hypotheses of the remark](hyp:hm,hs1,hs1',hs0,hs0'). -/
theorem sEffCRD_lt {m n₁ n₀ s₁ s₀ : ℝ} (hm : m = n₁ + n₀) (hs1 : 0 < s₁) (hs1' : s₁ < n₁)
    (hs0 : 0 < s₀) (hs0' : s₀ < n₀) : sEffCRD m n₁ n₀ s₁ s₀ < m := by
  have hmpos : 0 < m := by linarith
  have hr : (1 / n₁ + 1 / n₀) / (1 / s₁ + 1 / s₀) < 1 :=
    (div_lt_one (by positivity)).mpr
      (add_lt_add (one_div_lt_one_div_of_lt hs1 hs1') (one_div_lt_one_div_of_lt hs0 hs0'))
  unfold sEffCRD
  exact mul_lt_of_lt_one_right hmpos hr

/-- **The proportional case of the remark.** Under the hypotheses of `neyman_connection_prop`,
[`(1 − s_eff/n) V̂ = V̂_Neyman`](goal). -/
theorem neyman_prop_corrected {K : ℕ} (hK : K ≤ n) (s₁ s₀ : ℕ) (h1 : 1 ≤ s₁) (hs₁ : s₁ < K)
    (h0 : 1 ≤ s₀) (hs₀ : s₀ < n - K) (hprop : (s₁ : ℝ) * ((n : ℝ) - K) = s₀ * K)
    (a b : Fin n → ℝ) (w : Fin n → Bool) (hw : (crd K hK).p w ≠ 0) :
    (1 - sEffCRD n K (n - K : ℕ) s₁ s₀ / n)
        * njVar (crdRule K hK s₁ s₀ hs₁.le hs₀.le) (sEffCRD n K (n - K : ℕ) s₁ s₀)
          (dimSUTVA K a b) (proxySUTVA K s₁ s₀ a b) w
      = varHat K a b w := by
  have hn0' : ((n - K : ℕ) : ℝ) = (n : ℝ) - K := Nat.cast_sub hK
  have hs1 : (0 : ℝ) < s₁ := by exact_mod_cast h1
  have hs0 : (0 : ℝ) < s₀ := by exact_mod_cast h0
  have hs1K : (s₁ : ℝ) < K := by exact_mod_cast hs₁
  have hs0n : (s₀ : ℝ) < (n : ℝ) - K := by rw [← hn0']; exact_mod_cast hs₀
  have hnpos : (0 : ℝ) < n := by linarith
  have hd : (0 : ℝ) < n - s₁ - s₀ := by linarith
  have hseff : sEffCRD n K (n - K : ℕ) s₁ s₀ = s₁ + s₀ := by
    rw [hn0']
    exact sEffCRD_of_prop (by ring) (by linarith) (by linarith) hs1 hs0
      (by linear_combination hprop)
  rw [neyman_connection_prop hK s₁ s₀ h1 hs₁ h0 hs₀ hprop a b w hw, hseff]
  have hd' := hd.ne'
  have hn' := hnpos.ne'
  field_simp
  ring

/-! ### Proposition S3: admissibility of `a Ŝ²_T/n₁ + b Ŝ²_C/n₀` -/

/-- [`V̂(a, b) = a Ŝ²_T/n₁ + b Ŝ²_C/n₀`](goal) for [coefficients `a`, `b`](hyp:a,b) and [a table of
potential outcomes](hyp:Y1,Y0). -/
noncomputable def vHatAB (K : ℕ) (a b : ℝ) (Y1 Y0 : Fin n → ℝ) (w : Fin n → Bool) : ℝ :=
  a * (ShatTreated K Y1 w / K) + b * (ShatControl K Y0 w / ((n : ℝ) - K))

variable {K : ℕ} (hK : K ≤ n)

/-- [`V̂(a, b)` is conservative](goal): `E V̂(a, b) ≥ Var τ̂` for every table of potential outcomes,
under [the CRD](hyp:hK). -/
def ConservativeAB (a b : ℝ) : Prop :=
  ∀ Y1 Y0 : Fin n → ℝ, (crd K hK).Var (dimSUTVA K Y1 Y0) ≤ (crd K hK).E (vHatAB K a b Y1 Y0)

/-- [`V̂(a', b')` dominates `V̂(a, b)`](goal): its expectation is no larger for every table and
smaller for one. -/
def DominatesAB (a' b' a b : ℝ) : Prop :=
  (∀ Y1 Y0 : Fin n → ℝ, (crd K hK).E (vHatAB K a' b' Y1 Y0) ≤ (crd K hK).E (vHatAB K a b Y1 Y0))
    ∧ ∃ Y1 Y0 : Fin n → ℝ,
      (crd K hK).E (vHatAB K a' b' Y1 Y0) < (crd K hK).E (vHatAB K a b Y1 Y0)

/-- [`V̂(a, b)` is admissible](goal): it is conservative and no conservative `V̂(a', b')` with `a',
b' > 0` dominates it. -/
def AdmissibleAB (a b : ℝ) : Prop :=
  ConservativeAB hK a b
    ∧ ∀ a' b', 0 < a' → 0 < b' → ConservativeAB hK a' b' → ¬ DominatesAB hK a' b' a b

/-- The per-unit bias form `(a − 1)u²/n₁ + (b − 1)v²/n₀ + (u − v)²/(n₁ + n₀)`. -/
noncomputable def biasQ (n₁ n₀ a b u v : ℝ) : ℝ :=
  (a - 1) / n₁ * u ^ 2 + (b - 1) / n₀ * v ^ 2 + 1 / (n₁ + n₀) * (u - v) ^ 2

include hK in
/-- [`E V̂(a, b) = a S₁²/n₁ + b S₀²/n₀`](goal) under [the CRD](hyp:hK) with [`n₁ ≥ 2`](hyp:hK2) and
[`n₀ ≥ 2`](hyp:hKn2). -/
lemma E_vHatAB (hK2 : 2 ≤ K) (hKn2 : K + 2 ≤ n) (a b : ℝ) (Y1 Y0 : Fin n → ℝ) :
    (crd K hK).E (vHatAB K a b Y1 Y0) = a * (S1 Y1 / K) + b * (S0 Y0 / ((n : ℝ) - K)) := by
  have e1 := E_ShatTreated (K := K) (a := Y1) (ρ := crd K hK) (hK2 := hK2) (hKn2 := hKn2)
    (hmean := fun j => crd_mean K hK j) (hpair := fun j k hjk => crd_pair K hK j k hjk)
    (hsupp := fun w hw => crd_supp K hK w hw)
  have e0 := E_ShatControl (K := K) (b := Y0) (ρ := crd K hK) (hK2 := hK2) (hKn2 := hKn2)
    (hmean := fun j => crd_mean K hK j) (hpair := fun j k hjk => crd_pair K hK j k hjk)
    (hsupp := fun w hw => crd_supp K hK w hw)
  unfold vHatAB
  rw [FiniteDesign.E_add, FiniteDesign.E_const_mul, FiniteDesign.E_const_mul, E_div_const,
    E_div_const, e1, e0]

/-- `τ̂ = −tauHat` (Causalean's `tauHat` is control minus treated). -/
lemma dimSUTVA_eq_neg_tauHat (Y1 Y0 : Fin n → ℝ) (w : Fin n → Bool) :
    dimSUTVA K Y1 Y0 w = -(tauHat K Y1 Y0 w) := by
  have e1 : ∑ i ∈ treatedSet w, yObs Y1 Y0 w i
      = ∑ j, Y1 j * Causalean.Experimentation.DesignBased.T j w := by
    rw [sum_congr rfl fun i hi => yObs_of_mem hi, ← sum_T_mul]
    exact sum_congr rfl fun j _ => mul_comm _ _
  have e2 : ∑ i ∈ (treatedSet w)ᶜ, yObs Y1 Y0 w i
      = ∑ j, Y0 j * (1 - Causalean.Experimentation.DesignBased.T j w) := by
    rw [sum_congr rfl fun i hi => yObs_of_mem_compl hi, ← sum_one_sub_T_mul]
    exact sum_congr rfl fun j _ => mul_comm _ _
  unfold dimSUTVA tauHat
  rw [e1, e2]
  ring

include hK in
/-- [`Var τ̂ = S₁²/n₁ + S₀²/n₀ − S²_τ/n`](goal) under [the CRD](hyp:hK) with [`0 < n₁ < n`](hyp:hK0,
hKn). -/
lemma Var_dimSUTVA (hK0 : 0 < K) (hKn : K < n) (Y1 Y0 : Fin n → ℝ) :
    (crd K hK).Var (dimSUTVA K Y1 Y0) = S1 Y1 / K + S0 Y0 / ((n : ℝ) - K) - Stau Y1 Y0 / n := by
  rw [(crd K hK).Var_congr (dimSUTVA_eq_neg_tauHat Y1 Y0), Var_neg]
  exact Var_tauHat_CRD K Y1 Y0 hK0 hKn

include hK in
/-- **The bias as a sum over units.** [`E V̂(a, b) − Var τ̂ = (n − 1)⁻¹ ∑_j Q(x_j, y_j)`](goal) with
`x_j = Y_j(1) − Ȳ(1)`, `y_j = Y_j(0) − Ȳ(0)` and `Q = biasQ`, for [`n₁, n₀ ≥ 2`](hyp:hK2,hKn2). -/
lemma bias_eq (hK2 : 2 ≤ K) (hKn2 : K + 2 ≤ n) (a b : ℝ) (Y1 Y0 : Fin n → ℝ) :
    (crd K hK).E (vHatAB K a b Y1 Y0) - (crd K hK).Var (dimSUTVA K Y1 Y0)
      = (∑ j, biasQ K ((n : ℝ) - K) a b (Y1 j - popMeanV Y1) (Y0 j - popMeanV Y0))
        / ((n : ℝ) - 1) := by
  rw [E_vHatAB hK hK2 hKn2, Var_dimSUTVA hK (by omega) (by omega)]
  have hK2r : (2 : ℝ) ≤ K := by exact_mod_cast hK2
  have hKn2r : (K : ℝ) + 2 ≤ n := by exact_mod_cast hKn2
  have d1 : (K : ℝ) ≠ 0 := by linarith
  have d2 : (n : ℝ) - K ≠ 0 := by linarith
  have d3 : (n : ℝ) ≠ 0 := by linarith
  have d4 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hst : ∑ j, ((Y1 j - Y0 j) - (popMeanV Y1 - popMeanV Y0)) ^ 2
      = ∑ j, ((Y1 j - popMeanV Y1) - (Y0 j - popMeanV Y0)) ^ 2 :=
    sum_congr rfl fun j _ => by ring
  unfold S1 S0 Stau biasQ
  rw [show (K : ℝ) + ((n : ℝ) - K) = n by ring, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hst]
  field_simp
  ring

/-- **The quadratic condition.** For [positive `n₁`, `n₀`](hyp:h1,h0) and [positive `a`,
`b`](hyp:ha,hb), [`Q(u, v) ≥ 0` for all real `u`, `v` iff `p₀/a + p₁/b ≤ 1`](goal), `p₀ = n₀/(n₁ +
n₀)`, `p₁ = n₁/(n₁ + n₀)`. -/
lemma quad_nonneg_iff {n₁ n₀ a b : ℝ} (h1 : 0 < n₁) (h0 : 0 < n₀) (ha : 0 < a) (hb : 0 < b) :
    (∀ u v, 0 ≤ biasQ n₁ n₀ a b u v) ↔ n₀ / (n₁ + n₀) / a + n₁ / (n₁ + n₀) / b ≤ 1 := by
  have hN : 0 < n₁ + n₀ := by linarith
  have hcond : n₀ / (n₁ + n₀) / a + n₁ / (n₁ + n₀) / b
      = (n₀ * b + n₁ * a) / ((n₁ + n₀) * a * b) := by
    field_simp
  rw [hcond, div_le_one (by positivity)]
  have hpos : 0 < n₁ * n₀ * (n₁ + n₀) := by positivity
  have hG : ∀ u v, biasQ n₁ n₀ a b u v * (n₁ * n₀ * (n₁ + n₀))
      = n₀ * (a * (n₁ + n₀) - n₀) * u ^ 2 + n₁ * (b * (n₁ + n₀) - n₁) * v ^ 2
        - 2 * (n₁ * n₀) * u * v := by
    intro u v
    unfold biasQ
    field_simp
    ring
  constructor
  · intro hQ
    have hG' : ∀ u v, 0 ≤ n₀ * (a * (n₁ + n₀) - n₀) * u ^ 2
        + n₁ * (b * (n₁ + n₀) - n₁) * v ^ 2 - 2 * (n₁ * n₀) * u * v := fun u v => by
      rw [← hG]; exact mul_nonneg (hQ u v) hpos.le
    have hid : n₀ * (a * (n₁ + n₀) - n₀) * (n₁ * (b * (n₁ + n₀) - n₁)) - (n₁ * n₀) ^ 2
        = n₀ * n₁ * (n₁ + n₀) * ((n₁ + n₀) * a * b - (n₀ * b + n₁ * a)) := by ring
    generalize hA : n₀ * (a * (n₁ + n₀) - n₀) = A at hG' hid
    generalize hB : n₁ * (b * (n₁ + n₀) - n₁) = B at hG' hid
    generalize hc : n₁ * n₀ = c at hG' hid
    have hc0 : 0 < c := hc ▸ mul_pos h1 h0
    have e1 := hG' c A
    have e2 := hG' B c
    have e3 := hG' 1 1
    have hsum : 0 ≤ (A + B) * (A * B - c ^ 2) := by nlinarith [e1, e2]
    have hAB : 0 ≤ A * B - c ^ 2 := (mul_nonneg_iff_of_pos_left (by linarith)).mp hsum
    rw [hid] at hAB
    have := (mul_nonneg_iff_of_pos_left (by positivity : 0 < n₀ * n₁ * (n₁ + n₀))).mp hAB
    linarith
  · intro hcnd u v
    have hP : 0 < a * (n₁ + n₀) - n₀ := by
      by_contra hP
      push Not at hP
      nlinarith [mul_le_mul_of_nonneg_right hP hb.le, mul_pos h1 ha]
    have hA : 0 < n₀ * (a * (n₁ + n₀) - n₀) := mul_pos h0 hP
    have hAB : 0 ≤ n₀ * (a * (n₁ + n₀) - n₀) * (n₁ * (b * (n₁ + n₀) - n₁)) - (n₁ * n₀) ^ 2 := by
      have : n₀ * (a * (n₁ + n₀) - n₀) * (n₁ * (b * (n₁ + n₀) - n₁)) - (n₁ * n₀) ^ 2
          = n₀ * n₁ * (n₁ + n₀) * ((n₁ + n₀) * a * b - (n₀ * b + n₁ * a)) := by ring
      rw [this]
      exact mul_nonneg (by positivity) (by linarith)
    have hAG : 0 ≤ n₀ * (a * (n₁ + n₀) - n₀) * (biasQ n₁ n₀ a b u v * (n₁ * n₀ * (n₁ + n₀))) := by
      rw [hG]
      have : n₀ * (a * (n₁ + n₀) - n₀) * (n₀ * (a * (n₁ + n₀) - n₀) * u ^ 2
            + n₁ * (b * (n₁ + n₀) - n₁) * v ^ 2 - 2 * (n₁ * n₀) * u * v)
          = (n₀ * (a * (n₁ + n₀) - n₀) * u - n₁ * n₀ * v) ^ 2
            + (n₀ * (a * (n₁ + n₀) - n₀) * (n₁ * (b * (n₁ + n₀) - n₁)) - (n₁ * n₀) ^ 2)
              * v ^ 2 := by ring
      rw [this]
      exact add_nonneg (sq_nonneg _) (mul_nonneg hAB (sq_nonneg _))
    have := (mul_nonneg_iff_of_pos_left hA).mp hAG
    exact (mul_nonneg_iff_of_pos_right hpos).mp this

include hK in
/-- [`V̂(a, b)` is conservative iff `Q(u, v) ≥ 0` for all real `u`, `v`](goal), under [the
CRD](hyp:hK) with [`n₁, n₀ ≥ 2`](hyp:hK2,hKn2). The "only if" direction uses the positively
collinear tables `Y(1) = u z`, `Y(0) = v z` with `z` the indicator of unit `0`. -/
lemma conservative_iff_quad (hK2 : 2 ≤ K) (hKn2 : K + 2 ≤ n) (a b : ℝ) :
    ConservativeAB hK a b ↔ ∀ u v, 0 ≤ biasQ K ((n : ℝ) - K) a b u v := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
    linarith
  constructor
  · intro hcons u v
    have hn : 0 < n := by omega
    set j₀ : Fin n := ⟨0, hn⟩
    set z : Fin n → ℝ := fun j => if j = j₀ then 1 else 0 with hzdef
    have hz : ∑ j, z j = 1 := by simp [z]
    have hpm : ∀ t : ℝ, popMeanV (fun j => t * z j) = t / n := by
      intro t
      unfold popMeanV
      rw [← Finset.mul_sum, hz, mul_one]
    have h := sub_nonneg.mpr (hcons (fun j => u * z j) (fun j => v * z j))
    rw [bias_eq hK hK2 hKn2, hpm, hpm] at h
    have hterm : ∀ j, biasQ K ((n : ℝ) - K) a b (u * z j - u / n) (v * z j - v / n)
        = biasQ K ((n : ℝ) - K) a b u v * (z j - 1 / n) ^ 2 := by
      intro j; unfold biasQ; ring
    rw [sum_congr rfl fun j _ => hterm j, ← Finset.mul_sum] at h
    have hD : 0 < ∑ j, (z j - 1 / (n : ℝ)) ^ 2 := by
      have hle : (z j₀ - 1 / (n : ℝ)) ^ 2 ≤ ∑ j, (z j - 1 / (n : ℝ)) ^ 2 :=
        Finset.single_le_sum (f := fun j => (z j - 1 / (n : ℝ)) ^ 2)
          (fun j _ => sq_nonneg _) (mem_univ j₀)
      have hz0 : z j₀ = 1 := by simp [z]
      have hlt : 1 / (n : ℝ) < 1 := by
        rw [div_lt_one (by linarith)]; linarith
      have : 0 < (z j₀ - 1 / (n : ℝ)) ^ 2 := by
        rw [hz0]; exact pow_pos (by linarith) 2
      linarith
    by_contra hneg
    push Not at hneg
    have : biasQ K ((n : ℝ) - K) a b u v * (∑ j, (z j - 1 / (n : ℝ)) ^ 2) / ((n : ℝ) - 1) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hD) hn1
    linarith
  · intro hQ Y1 Y0
    have h := bias_eq hK hK2 hKn2 a b Y1 Y0
    have : 0 ≤ (∑ j, biasQ K ((n : ℝ) - K) a b (Y1 j - popMeanV Y1) (Y0 j - popMeanV Y0))
        / ((n : ℝ) - 1) :=
      div_nonneg (sum_nonneg fun j _ => hQ _ _) hn1.le
    linarith

include hK in
/-- **Prop S3 (i).** Under SUTVA and [the CRD](hyp:hK) with [`n₁, n₀ ≥ 2`](hyp:hK2,hKn2), for [real
`a, b > 0`](hyp:ha,hb), [`E V̂(a, b) ≥ Var τ̂` for every table of potential outcomes iff `p₀/a +
p₁/b ≤ 1`](goal), `p₀ = n₀/n`, `p₁ = n₁/n`. -/
theorem linear_conservative_iff (hK2 : 2 ≤ K) (hKn2 : K + 2 ≤ n) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) :
    ConservativeAB hK a b ↔ ((n : ℝ) - K) / n / a + (K : ℝ) / n / b ≤ 1 := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hn0 : (0 : ℝ) < (n : ℝ) - K := by
    have : (K : ℝ) + 2 ≤ n := by exact_mod_cast hKn2
    linarith
  rw [conservative_iff_quad hK hK2 hKn2, quad_nonneg_iff hK0 hn0 ha hb,
    show (K : ℝ) + ((n : ℝ) - K) = n by ring]

lemma S1_nonneg (x : Fin n → ℝ) (hn : 1 ≤ n) : 0 ≤ S1 x := by
  unfold S1
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact div_nonneg (sum_nonneg fun j _ => sq_nonneg _) (by linarith)

lemma S1_zero : S1 (fun _ : Fin n => (0 : ℝ)) = 0 := by
  unfold S1 popMeanV
  simp

include hK in
/-- **Prop S3 (ii).** Under the hypotheses of (i), [a conservative](hyp:hcons) `V̂(a, b)` [is
admissible iff `p₀/a + p₁/b = 1`](goal). -/
theorem linear_admissible_iff (hK2 : 2 ≤ K) (hKn2 : K + 2 ≤ n) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hcons : ConservativeAB hK a b) :
    AdmissibleAB hK a b ↔ ((n : ℝ) - K) / n / a + (K : ℝ) / n / b = 1 := by
  have hq := (linear_conservative_iff hK hK2 hKn2 ha hb).mp hcons
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hKn2r : (K : ℝ) + 2 ≤ n := by exact_mod_cast hKn2
  have hn0 : (0 : ℝ) < (n : ℝ) - K := by linarith
  have hnpos : (0 : ℝ) < n := by linarith
  have hp0 : 0 < ((n : ℝ) - K) / n := div_pos hn0 hnpos
  have hp1 : 0 < (K : ℝ) / n := div_pos hK0 hnpos
  have hE := E_vHatAB hK hK2 hKn2
  -- a table with `S₁² = σ > 0`
  have hn : 0 < n := by omega
  set j₀ : Fin n := ⟨0, hn⟩
  set z : Fin n → ℝ := fun j => if j = j₀ then 1 else 0 with hzdef
  have hσ : 0 < S1 z := by
    have hz : ∑ j, z j = 1 := by simp [z]
    unfold S1 popMeanV
    rw [hz]
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    refine div_pos ?_ hn1
    have hle : (z j₀ - 1 / (n : ℝ)) ^ 2 ≤ ∑ j, (z j - 1 / (n : ℝ)) ^ 2 :=
      Finset.single_le_sum (f := fun j => (z j - 1 / (n : ℝ)) ^ 2)
        (fun j _ => sq_nonneg _) (mem_univ j₀)
    have hz0 : z j₀ = 1 := by simp [z]
    have hlt : 1 / (n : ℝ) < 1 := by
      rw [div_lt_one hnpos]; linarith
    have : 0 < (z j₀ - 1 / (n : ℝ)) ^ 2 := by
      rw [hz0]; exact pow_pos (by linarith) 2
    linarith
  have hS0z : S0 z = S1 z := rfl
  have hS0zero : S0 (fun _ : Fin n => (0 : ℝ)) = 0 := S1_zero
  have hS1zero : S1 (fun _ : Fin n => (0 : ℝ)) = 0 := S1_zero
  constructor
  · rintro ⟨-, hadm⟩
    by_contra hne
    have hlt : ((n : ℝ) - K) / n / a + (K : ℝ) / n / b < 1 := lt_of_le_of_ne hq hne
    set q := ((n : ℝ) - K) / n / a + (K : ℝ) / n / b with hqdef
    have hqpos : 0 < q := add_pos (div_pos hp0 ha) (div_pos hp1 hb)
    refine hadm (q * a) (q * b) (mul_pos hqpos ha) (mul_pos hqpos hb) ?_ ⟨?_, ?_⟩
    · rw [linear_conservative_iff hK hK2 hKn2 (mul_pos hqpos ha) (mul_pos hqpos hb)]
      have : ((n : ℝ) - K) / n / (q * a) + (K : ℝ) / n / (q * b) = 1 := by
        rw [div_mul_eq_div_div_swap, div_mul_eq_div_div_swap, ← add_div, ← hqdef,
          div_self hqpos.ne']
      exact this.le
    · intro Y1 Y0
      rw [hE, hE]
      have h1 := S1_nonneg Y1 (by omega)
      have h0 := S1_nonneg (n := n) Y0 (by omega)
      have hs1 : 0 ≤ S1 Y1 / K := div_nonneg h1 hK0.le
      have hs0 : 0 ≤ S0 Y0 / ((n : ℝ) - K) := div_nonneg h0 hn0.le
      nlinarith [mul_nonneg (sub_nonneg.mpr hlt.le) (mul_nonneg ha.le hs1),
        mul_nonneg (sub_nonneg.mpr hlt.le) (mul_nonneg hb.le hs0)]
    · refine ⟨z, fun _ => 0, ?_⟩
      rw [hE, hE, hS0zero]
      simp only [zero_div, mul_zero, add_zero]
      have : 0 < a * (S1 z / K) := mul_pos ha (div_pos hσ hK0)
      nlinarith [mul_lt_mul_of_pos_right hlt this]
  · intro heq
    refine ⟨hcons, fun a' b' ha' hb' hcons' hdom => ?_⟩
    obtain ⟨hle, Y1, Y0, hlt⟩ := hdom
    have hq' := (linear_conservative_iff hK hK2 hKn2 ha' hb').mp hcons'
    have ha'a : a' ≤ a := by
      have h := hle z (fun _ => 0)
      rw [hE, hE, hS0zero] at h
      simp only [zero_div, mul_zero, add_zero] at h
      exact le_of_mul_le_mul_right h (div_pos hσ hK0)
    have hb'b : b' ≤ b := by
      have h := hle (fun _ => 0) z
      rw [hE, hE, hS1zero, hS0z] at h
      simp only [zero_div, mul_zero, zero_add] at h
      exact le_of_mul_le_mul_right h (div_pos hσ hn0)
    have hne : a' < a ∨ b' < b := by
      by_contra hcon
      push Not at hcon
      have e1 : a' = a := le_antisymm ha'a hcon.1
      have e2 : b' = b := le_antisymm hb'b hcon.2
      rw [e1, e2] at hlt
      exact lt_irrefl _ hlt
    rcases hne with h | h
    · have e1 := div_lt_div_of_pos_left hp0 ha' h
      have e2 := div_le_div_of_nonneg_left hp1.le hb' hb'b
      linarith
    · have e1 := div_le_div_of_nonneg_left hp0.le ha' ha'a
      have e2 := div_lt_div_of_pos_left hp1 hb' h
      linarith

/-- **The corollary of Prop S3.** Under SUTVA and [the CRD](hyp:hK) with [`1 ≤ s₁ < n₁`](hyp:h1,
hs₁) and [`1 ≤ s₀ < n₀`](hyp:h0,hs₀), let `c = 1 − s_eff/n` (Prop 7's `s_eff`). Then [`c V̂ =
V̂(cα, cβ)` on the support, and `V̂(cα, cβ)` is admissible](goal). -/
theorem corrected_nj_admissible (s₁ s₀ : ℕ) (h1 : 1 ≤ s₁) (hs₁ : s₁ < K) (h0 : 1 ≤ s₀)
    (hs₀ : s₀ < n - K) :
    (∀ (Y1 Y0 : Fin n → ℝ) (w : Fin n → Bool), (crd K hK).p w ≠ 0 →
        (1 - sEffCRD n K (n - K : ℕ) s₁ s₀ / n)
          * njVar (crdRule K hK s₁ s₀ hs₁.le hs₀.le) (sEffCRD n K (n - K : ℕ) s₁ s₀)
            (dimSUTVA K Y1 Y0) (proxySUTVA K s₁ s₀ Y1 Y0) w
        = vHatAB K ((1 - sEffCRD n K (n - K : ℕ) s₁ s₀ / n) * alphaNJ n K ((n : ℝ) - K) s₁ s₀)
            ((1 - sEffCRD n K (n - K : ℕ) s₁ s₀ / n) * betaNJ n K ((n : ℝ) - K) s₁ s₀) Y1 Y0 w)
      ∧ AdmissibleAB hK ((1 - sEffCRD n K (n - K : ℕ) s₁ s₀ / n) * alphaNJ n K ((n : ℝ) - K) s₁ s₀)
          ((1 - sEffCRD n K (n - K : ℕ) s₁ s₀ / n) * betaNJ n K ((n : ℝ) - K) s₁ s₀) := by
  have hn0' : ((n - K : ℕ) : ℝ) = (n : ℝ) - K := Nat.cast_sub hK
  have hs1 : (0 : ℝ) < s₁ := by exact_mod_cast h1
  have hs0 : (0 : ℝ) < s₀ := by exact_mod_cast h0
  have hs1K : (s₁ : ℝ) < K := by exact_mod_cast hs₁
  have hs0n : (s₀ : ℝ) < (n : ℝ) - K := by rw [← hn0']; exact_mod_cast hs₀
  have hnpos : (0 : ℝ) < n := by linarith
  have hm : (n : ℝ) = K + ((n : ℝ) - K) := by ring
  rw [hn0']
  have hlt := sEffCRD_lt hm hs1 hs1K hs0 hs0n
  set c := 1 - sEffCRD n K ((n : ℝ) - K) s₁ s₀ / n with hcdef
  have hc : 0 < c := by
    have : sEffCRD n K ((n : ℝ) - K) s₁ s₀ / n < 1 := (div_lt_one hnpos).mpr hlt
    linarith
  have hn0 : (0 : ℝ) < (n : ℝ) - K := by linarith
  have hK0 : (0 : ℝ) < K := by linarith
  have hα : 0 < alphaNJ n K ((n : ℝ) - K) s₁ s₀ := by
    unfold alphaNJ
    exact mul_pos (mul_pos (div_pos (by linarith) hs0) (div_pos hn0 hnpos))
      (div_pos hK0 (sub_pos.mpr hs1K))
  have hβ : 0 < betaNJ n K ((n : ℝ) - K) s₁ s₀ := by
    unfold betaNJ
    exact mul_pos (mul_pos (div_pos (by linarith) hs1) (div_pos hK0 hnpos))
      (div_pos hn0 (sub_pos.mpr hs0n))
  have hK2 : 2 ≤ K := by omega
  have hKn2 : K + 2 ≤ n := by omega
  have hrem := remark_factor hm hs1 hs1K hs0 hs0n
  rw [← hcdef] at hrem
  have hsum : ((n : ℝ) - K) / n / (c * alphaNJ n K ((n : ℝ) - K) s₁ s₀)
      + (K : ℝ) / n / (c * betaNJ n K ((n : ℝ) - K) s₁ s₀) = 1 := by
    rw [div_mul_eq_div_div_swap, div_mul_eq_div_div_swap, ← add_div, hrem, div_self hc.ne']
  refine ⟨fun Y1 Y0 w hw => ?_, ?_⟩
  · have h := neyman_connection hK s₁ s₀ h1 hs₁ h0 hs₀ Y1 Y0 w hw
    rw [hn0'] at h
    rw [h]
    unfold vHatAB
    ring
  · have hcons : ConservativeAB hK (c * alphaNJ n K ((n : ℝ) - K) s₁ s₀)
        (c * betaNJ n K ((n : ℝ) - K) s₁ s₀) :=
      (linear_conservative_iff hK hK2 hKn2 (mul_pos hc hα) (mul_pos hc hβ)).mpr hsum.le
    exact (linear_admissible_iff hK hK2 hKn2 (mul_pos hc hα) (mul_pos hc hβ) hcons).mpr hsum

end Neyman

end NeymanJackknife
end ExperimentLib
