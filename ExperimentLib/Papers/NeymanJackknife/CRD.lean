/-
Park & Wager (arXiv:2604.24017v2), Proposition 7 (`spectral_CRT_k`) and Proposition 8
(`strat_spec_main`): the Neyman Jackknife under the completely randomized design (CRD) and the
stratified CRD. Numbering is v2's.

The design is Causalean's `crd K hK` on `Fin n → Bool` (uniform over the assignments with exactly
`K` treated units; `n₁ = K`, `n₀ = n − K`, `m = n`). `T(w)` is `treatedSet w` and `C(w)` its
complement.

* The rule: `crdMu`, `crdRule` (draw `s₁` treated and `s₀` control units uniformly).
  `sum_split` and `sum_crdMu_mul` reindex `∑_A μ(w, A) F(A)` as the double sum over
  `A ⊆ T(w)`, `|A| = s₁` and `B ⊆ C(w)`, `|B| = s₀`.
* Prop 7, the estimator: `njVar_crdRule` (eq. (crd_est), with `s_eff` the claimed value
  `sEffCRD`), `mc_factor_crd` (eq. (CRD_est_MC)), `sEffCRD_of_prop` (`s₁ : s₀ = n₁ : n₀` gives
  `s_eff = s₁ + s₀`).
* Prop 7, the gap: only the upper bound, `poincareGap_crdRule_le` and `sEff_crdRule_le`: the
  spectral gap is at most `(1/n₁ + 1/n₀)/(1/s₁ + 1/s₀)`, witnessed by `f(W) = W_j`. The matching
  lower bound (Lemma S1, through the Johnson-scheme spectrum of Filmus 2016, Lemma 18) is not
  formalized, so `njVar_crdRule` is stated with the paper's value of `s_eff`, not with `sEff`.
* Prop 8, the coefficients: `strat_coef` (eqs. (stratified_est) and (stratified_est_MC)), pure
  arithmetic. The stratified gap (Lemma S2) is not formalized.
-/
module

public import ExperimentLib.Papers.NeymanJackknife.Gibbs
public import Causalean.Experimentation.TwoStageInterference.CompleteRandomization
public import Mathlib.Tactic.LinearCombination
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open Causalean.Experimentation.TwoStageInterference (crd crd_supp crd_mean crd_prop_true)

namespace ExperimentLib
namespace NeymanJackknife

/-! ### Splitting a subset into its treated and control parts -/

section Split

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma union_inter_of_subset {A B T : Finset ι} (hA : A ⊆ T) (hB : B ⊆ Tᶜ) :
    (A ∪ B) ∩ T = A := by
  ext x
  simp only [mem_inter, mem_union]
  constructor
  · rintro ⟨hx | hx, hxT⟩
    · exact hx
    · exact absurd hxT (mem_compl.mp (hB hx))
  · intro hx
    exact ⟨Or.inl hx, hA hx⟩

lemma union_inter_compl_of_subset {A B T : Finset ι} (hA : A ⊆ T) (hB : B ⊆ Tᶜ) :
    (A ∪ B) ∩ Tᶜ = B := by
  ext x
  simp only [mem_inter, mem_union]
  constructor
  · rintro ⟨hx | hx, hxT⟩
    · exact absurd (hA hx) (mem_compl.mp hxT)
    · exact hx
  · intro hx
    exact ⟨Or.inr hx, hB hx⟩

lemma inter_union_inter_compl (A T : Finset ι) : A ∩ T ∪ A ∩ Tᶜ = A := by
  rw [← inter_union_distrib_left, union_compl, inter_univ]

/-- **Reindexing.** [Summing `F` over the subsets with `s₁` points in `T` and `s₀` outside it is
the double sum over `A ⊆ T`, `|A| = s₁` and `B ⊆ Tᶜ`, `|B| = s₀` of `F(A ∪ B)`](goal), for [any
`T`](hyp:T). -/
theorem sum_split (T : Finset ι) (s₁ s₀ : ℕ) (F : Finset ι → ℝ) :
    (∑ A, if (A ∩ T).card = s₁ ∧ (A ∩ Tᶜ).card = s₀ then F A else 0)
      = ∑ A ∈ T.powersetCard s₁, ∑ B ∈ Tᶜ.powersetCard s₀, F (A ∪ B) := by
  rw [← Finset.sum_filter, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => p.1 ∪ p.2) (fun A => (A ∩ T, A ∩ Tᶜ)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A, B⟩ h
    rw [mem_product, mem_powersetCard, mem_powersetCard] at h
    obtain ⟨⟨hA, hA'⟩, hB, hB'⟩ := h
    rw [mem_filter]
    refine ⟨mem_univ _, ?_, ?_⟩
    · dsimp only; rw [union_inter_of_subset hA hB, hA']
    · dsimp only; rw [union_inter_compl_of_subset hA hB, hB']
  · intro A h
    rw [mem_filter] at h
    rw [mem_product, mem_powersetCard, mem_powersetCard]
    exact ⟨⟨inter_subset_right, h.2.1⟩, inter_subset_right, h.2.2⟩
  · rintro ⟨A, B⟩ h
    rw [mem_product, mem_powersetCard, mem_powersetCard] at h
    obtain ⟨⟨hA, -⟩, hB, -⟩ := h
    dsimp only
    rw [union_inter_of_subset hA hB, union_inter_compl_of_subset hA hB]
  · intro A _
    exact inter_union_inter_compl A T
  · intro p _
    rfl

end Split

/-! ### Counting subsets through a point -/

section Count

variable {α : Type*} [DecidableEq α]

/-- [`#{A ⊆ s : |A| = k, j ∈ A} = C(|s| − 1, k − 1)`](goal) for [`j ∈ s`](hyp:hj) and [`k ≥
1`](hyp:hk). -/
lemma card_powersetCard_mem (s : Finset α) {j : α} (hj : j ∈ s) {k : ℕ} (hk : 1 ≤ k) :
    ((s.powersetCard k).filter (fun A => j ∈ A)).card = (s.card - 1).choose (k - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [card_powersetCard_filter_mem_succ s j hj k, card_powersetCard, card_erase_of_mem hj]
  simp

lemma sum_powersetCard_ite_mem (s : Finset α) {j : α} (hj : j ∈ s) {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    ∑ A ∈ s.powersetCard k, (if j ∈ A then x else 0)
      = ((s.card - 1).choose (k - 1) : ℝ) * x := by
  rw [← Finset.sum_filter, sum_const, card_powersetCard_mem s hj hk, nsmul_eq_mul]

/-- `s C(N, s) = N C(N − 1, s − 1)`. -/
lemma choose_mul_eq {N s : ℕ} (hs : 1 ≤ s) (hN : 1 ≤ N) :
    (s : ℝ) * N.choose s = N * (N - 1).choose (s - 1) := by
  obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have h : (((N + 1 : ℕ) : ℝ)) * (N.choose s : ℝ)
      = ((N + 1).choose (s + 1) : ℝ) * ((s + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq N s
  simp only [Nat.add_sub_cancel]
  linarith

end Count

/-- Two statistics that [agree on the support](hyp:h) of [a design](hyp:D) have [the same
expectation](goal). -/
lemma E_congr_of_supp {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) {X Y : Ω → ℝ}
    (h : ∀ w, D.p w ≠ 0 → X w = Y w) : D.E X = D.E Y := by
  unfold FiniteDesign.E
  refine sum_congr rfl fun w _ => ?_
  by_cases hw : D.p w = 0
  · rw [hw, zero_mul, zero_mul]
  · rw [h w hw]

/-! ### The completely randomized design and its subset-sampling rule -/

section CRD

variable {n : ℕ} (K : ℕ) (hK : K ≤ n)

/-- [The treated set](goal) `T(w) = {j : w_j = 1}` of [an assignment](hyp:w). -/
def treatedSet (w : Fin n → Bool) : Finset (Fin n) := univ.filter fun j => w j = true

lemma mem_treatedSet {w : Fin n → Bool} {j : Fin n} : j ∈ treatedSet w ↔ w j = true := by
  simp [treatedSet]

/-- [On the support of the CRD](hyp:hw) [exactly `K` units are treated](goal). -/
lemma card_treatedSet_of_p (w : Fin n → Bool) (hw : (crd K hK).p w ≠ 0) :
    (treatedSet w).card = K := by
  have h := crd_supp K hK w hw
  have h' : (∑ j, FiniteDesign.ind (fun w : Fin n → Bool => w j = true) w)
      = ((treatedSet w).card : ℝ) := by
    simp [FiniteDesign.ind, treatedSet]
  rw [h'] at h
  exact_mod_cast h

lemma card_compl_treatedSet_of_p (w : Fin n → Bool) (hw : (crd K hK).p w ≠ 0) :
    (treatedSet w)ᶜ.card = n - K := by
  rw [card_compl, Fintype.card_fin, card_treatedSet_of_p K hK w hw]

/-- [The rule of Prop 7](goal): `μ(w, A) = 1/(C(n₁, s₁) C(n₀, s₀))` if [`A` has `s₁` treated and
`s₀` control units](hyp:s₁,s₀) under `w`, else `0`. -/
noncomputable def crdMu (s₁ s₀ : ℕ) (w : Fin n → Bool) (A : Finset (Fin n)) : ℝ :=
  if (A ∩ treatedSet w).card = s₁ ∧ (A ∩ (treatedSet w)ᶜ).card = s₀ then
    1 / ((K.choose s₁ : ℝ) * ((n - K).choose s₀ : ℝ)) else 0

/-- **Reindexing the rule.** For [every assignment](hyp:w) and [every `G`](hyp:G), [`∑_A μ(w, A)
G(A) = (1/(C(n₁, s₁) C(n₀, s₀))) ∑_{A ⊆ T(w), |A| = s₁} ∑_{B ⊆ C(w), |B| = s₀} G(A ∪ B)`](goal). -/
theorem sum_crdMu_mul (s₁ s₀ : ℕ) (w : Fin n → Bool) (G : Finset (Fin n) → ℝ) :
    ∑ A, crdMu K s₁ s₀ w A * G A
      = 1 / ((K.choose s₁ : ℝ) * ((n - K).choose s₀ : ℝ))
        * ∑ A ∈ (treatedSet w).powersetCard s₁, ∑ B ∈ (treatedSet w)ᶜ.powersetCard s₀,
            G (A ∪ B) := by
  rw [← sum_split (treatedSet w) s₁ s₀ G, Finset.mul_sum]
  refine sum_congr rfl fun A _ => ?_
  unfold crdMu
  split_ifs <;> ring

/-- **The subset-sampling rule of Prop 7** for [the CRD](hyp:hK): `S` is a uniformly random set of
[`s₁ ≤ n₁` treated](hyp:hs₁) and [`s₀ ≤ n₀` control](hyp:hs₀) units. [It is a probability on
subsets on the support](goal). -/
noncomputable def crdRule (s₁ s₀ : ℕ) (hs₁ : s₁ ≤ K) (hs₀ : s₀ ≤ n - K) :
    SubsetRule (crd K hK) where
  μ := crdMu K s₁ s₀
  nonneg w A _ := by
    unfold crdMu
    split_ifs
    · positivity
    · exact le_refl 0
  sum_one w hw := by
    have h := sum_crdMu_mul K s₁ s₀ w (fun _ => 1)
    simp only [mul_one] at h
    rw [h]
    simp only [sum_const, card_powersetCard, nsmul_eq_mul, mul_one,
      card_treatedSet_of_p K hK w hw, card_compl_treatedSet_of_p K hK w hw]
    have h1 : (K.choose s₁ : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hs₁).ne'
    have h0 : ((n - K).choose s₀ : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hs₀).ne'
    field_simp

lemma crdRule_mu (s₁ s₀ : ℕ) (hs₁ : s₁ ≤ K) (hs₀ : s₀ ≤ n - K) :
    (crdRule K hK s₁ s₀ hs₁ hs₀).μ = crdMu K s₁ s₀ := rfl

/-! ### Proposition 7: the estimator -/

/-- [The effective subset size claimed by Prop 7](goal), `s_eff = m (1/n₁ + 1/n₀)/(1/s₁ + 1/s₀)`,
for [`m`, `n₁`, `n₀`, `s₁`, `s₀`](hyp:m,n₁,n₀,s₁,s₀). -/
noncomputable def sEffCRD (m n₁ n₀ s₁ s₀ : ℝ) : ℝ := m * ((1 / n₁ + 1 / n₀) / (1 / s₁ + 1 / s₀))

/-- **Eq. (CRD_est_MC), the Monte Carlo factor.** For [`m ≠ 0`](hyp:hm), [`m/s_eff = (1/s₁ +
1/s₀)/(1/n₁ + 1/n₀)`](goal). -/
theorem mc_factor_crd {m : ℝ} (hm : m ≠ 0) (n₁ n₀ s₁ s₀ : ℝ) :
    m / sEffCRD m n₁ n₀ s₁ s₀ = (1 / s₁ + 1 / s₀) / (1 / n₁ + 1 / n₀) := by
  unfold sEffCRD
  rw [← div_div, div_self hm, one_div_div]

/-- **The proportional case** (after Prop 7). If [`m = n₁ + n₀`](hyp:hm) with [positive
sizes](hyp:h1,h0,hs1,hs0) and [`s₁ : s₀ = n₁ : n₀`](hyp:hprop), then [`s_eff = s₁ + s₀`](goal). -/
theorem sEffCRD_of_prop {m n₁ n₀ s₁ s₀ : ℝ} (hm : m = n₁ + n₀) (h1 : 0 < n₁) (h0 : 0 < n₀)
    (hs1 : 0 < s₁) (hs0 : 0 < s₀) (hprop : s₁ * n₀ = s₀ * n₁) :
    sEffCRD m n₁ n₀ s₁ s₀ = s₁ + s₀ := by
  unfold sEffCRD
  subst hm
  field_simp
  linear_combination (n₀ * s₀ - n₁ * s₁) * hprop

/-- The coefficient of eq. (crd_est): [`((1/s₁ + 1/s₀)/(1/N₁ + 1/N₀)) / (C(N₁, s₁) C(N₀, s₀)) =
((s₁ + s₀)/(N₁ + N₀)) / (C(N₁ − 1, s₁ − 1) C(N₀ − 1, s₀ − 1))`](goal) for [`1 ≤ s₁ ≤
N₁`](hyp:h1,h1') and [`1 ≤ s₀ ≤ N₀`](hyp:h0,h0'). -/
lemma crd_coef {N₁ N₀ s₁ s₀ : ℕ} (h1 : 1 ≤ s₁) (h1' : s₁ ≤ N₁) (h0 : 1 ≤ s₀) (h0' : s₀ ≤ N₀) :
    (1 / (s₁ : ℝ) + 1 / s₀) / (1 / (N₁ : ℝ) + 1 / N₀)
        * (1 / ((N₁.choose s₁ : ℝ) * N₀.choose s₀))
      = ((s₁ : ℝ) + s₀) / (N₁ + N₀)
        * (1 / (((N₁ - 1).choose (s₁ - 1) : ℝ) * (N₀ - 1).choose (s₀ - 1))) := by
  have e1 := choose_mul_eq h1 (h1.trans h1')
  have e0 := choose_mul_eq h0 (h0.trans h0')
  have p1 : (0 : ℝ) < ((N₁ - 1).choose (s₁ - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have p0 : (0 : ℝ) < ((N₀ - 1).choose (s₀ - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hs1 : (0 : ℝ) < s₁ := by exact_mod_cast h1
  have hs0 : (0 : ℝ) < s₀ := by exact_mod_cast h0
  have hN1 : (0 : ℝ) < N₁ := by exact_mod_cast h1.trans h1'
  have hN0 : (0 : ℝ) < N₀ := by exact_mod_cast h0.trans h0'
  have c1 : (N₁.choose s₁ : ℝ) = N₁ * (N₁ - 1).choose (s₁ - 1) / s₁ := by
    rw [eq_div_iff hs1.ne', mul_comm]; exact e1
  have c0 : (N₀.choose s₀ : ℝ) = N₀ * (N₀ - 1).choose (s₀ - 1) / s₀ := by
    rw [eq_div_iff hs0.ne', mul_comm]; exact e0
  rw [c1, c0]
  field_simp
  ring

variable {K hK}

/-- **Prop 7, eq. (crd_est).** Under [the CRD](hyp:hK) with [`1 ≤ s₁ ≤ n₁`](hyp:h1,hs₁) and [`1 ≤
s₀ ≤ n₀`](hyp:h0,hs₀), for [any estimator](hyp:f) and [proxy](hyp:g), [the Neyman Jackknife with
`s_eff = m (1/n₁ + 1/n₀)/(1/s₁ + 1/s₀)` is `((s₁ + s₀)/m) (C(n₁ − 1, s₁ − 1) C(n₀ − 1, s₀ − 1))⁻¹
∑_{A ⊆ T, |A| = s₁} ∑_{B ⊆ C, |B| = s₀} (f(W) − f^{(−A ⊔ B)})²`](goal). It holds at every `w`,
not only on the support. -/
theorem njVar_crdRule (s₁ s₀ : ℕ) (h1 : 1 ≤ s₁) (hs₁ : s₁ ≤ K) (h0 : 1 ≤ s₀) (hs₀ : s₀ ≤ n - K)
    (f : (Fin n → Bool) → ℝ) (g : Finset (Fin n) → (Fin n → Bool) → ℝ) (w : Fin n → Bool) :
    njVar (crdRule K hK s₁ s₀ hs₁ hs₀) (sEffCRD n K (n - K : ℕ) s₁ s₀) f g w
      = ((s₁ : ℝ) + s₀) / n
          * (1 / (((K - 1).choose (s₁ - 1) : ℝ) * ((n - K - 1).choose (s₀ - 1))))
          * ∑ A ∈ (treatedSet w).powersetCard s₁, ∑ B ∈ (treatedSet w)ᶜ.powersetCard s₀,
              (f w - g (A ∪ B) w) ^ 2 := by
  have hn : (n : ℝ) = K + ((n - K : ℕ) : ℝ) := by rw [Nat.cast_sub hK]; ring
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold njVar njSum
  rw [crdRule_mu, sum_crdMu_mul, Fintype.card_fin, ← mul_assoc,
    mc_factor_crd hnpos.ne', crd_coef h1 hs₁ h0 hs₀, ← hn]

/-! ### Proposition 7: the gap, upper bound -/

/-- **Prop 7, upper bound on the gap.** Under [the CRD](hyp:hK) with [`1 ≤ s₁ ≤ n₁`](hyp:h1,hs₁)
and [`1 ≤ s₀ ≤ n₀`](hyp:h0,hs₀), [the spectral gap of Gibbs rerandomization is at most `(1/n₁ +
1/n₀)/(1/s₁ + 1/s₀)`](goal). The witness is `f(W) = W_j`: its Dirichlet form is at most `E(W_j −
Y)²` for the `(S, W_{−S})`-measurable `Y = s₁/(s₁ + s₀)` if `j ∈ S`, `W_j` otherwise, which is
`s₁ s₀/(m (s₁ + s₀))`, and `Var W_j = n₁ n₀/m²`. -/
theorem poincareGap_crdRule_le (s₁ s₀ : ℕ) (h1 : 1 ≤ s₁) (hs₁ : s₁ ≤ K) (h0 : 1 ≤ s₀)
    (hs₀ : s₀ ≤ n - K) :
    poincareGap (crd K hK) (gibbsKernel (crdRule K hK s₁ s₀ hs₁ hs₀))
      ≤ (1 / (K : ℝ) + 1 / ((n - K : ℕ) : ℝ)) / (1 / (s₁ : ℝ) + 1 / s₀) := by
  set R := crdRule K hK s₁ s₀ hs₁ hs₀
  have hn : 0 < n := by omega
  have hKn : K < n := by omega
  set j : Fin n := ⟨0, hn⟩
  set f : (Fin n → Bool) → ℝ := FiniteDesign.ind (fun w : Fin n → Bool => w j = true)
  set c : ℝ := (s₁ : ℝ) / (s₁ + s₀)
  set Y : Finset (Fin n) → (Fin n → Bool) → ℝ := fun A w => if j ∈ A then c else f w
  have hY : Computable Y := by
    intro A w w' h
    by_cases hj : j ∈ A
    · simp only [Y, hj, ite_true]
    · simp only [Y, hj, ite_false, f, FiniteDesign.ind, h j hj]
  -- the Dirichlet form is at most the error of `Y`
  have hdir : dirichlet (crd K hK) (gibbsKernel R) f ≤ (crd K hK).E (njSum R f Y) := by
    rw [dirichlet_gibbsKernel, E_njSum]
    exact E_sq_sub_fibreE_le _ _ _ _ (fibreConst_proxy Y hY)
  -- real-valued sizes
  have hs1 : (0 : ℝ) < s₁ := by exact_mod_cast h1
  have hs0 : (0 : ℝ) < s₀ := by exact_mod_cast h0
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hn0' : ((n - K : ℕ) : ℝ) = (n : ℝ) - K := Nat.cast_sub hK
  have hn0 : (0 : ℝ) < (n : ℝ) - K := by
    have : (K : ℝ) < n := by exact_mod_cast hKn
    linarith
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have pK1 : (0 : ℝ) < ((K - 1).choose (s₁ - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have pN1 : (0 : ℝ) < ((n - K - 1).choose (s₀ - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have eK := choose_mul_eq h1 (show 1 ≤ K by omega)
  have eN := choose_mul_eq h0 (show 1 ≤ n - K by omega)
  rw [hn0'] at eN
  have cK : (K.choose s₁ : ℝ) = K * (K - 1).choose (s₁ - 1) / s₁ := by
    rw [eq_div_iff hs1.ne', mul_comm]; exact eK
  have cN : ((n - K).choose s₀ : ℝ) = ((n : ℝ) - K) * (n - K - 1).choose (s₀ - 1) / s₀ := by
    rw [eq_div_iff hs0.ne', mul_comm]; exact eN
  -- `njSum R f Y` on the support
  set u : ℝ := (s₁ : ℝ) / K * (1 - c) ^ 2
  set v : ℝ := (s₀ : ℝ) / ((n : ℝ) - K) * c ^ 2
  have hpt : ∀ w, (crd K hK).p w ≠ 0 → njSum R f Y w = v + (u - v) * f w := by
    intro w hw
    have hT := card_treatedSet_of_p K hK w hw
    have hC := card_compl_treatedSet_of_p K hK w hw
    unfold njSum
    rw [crdRule_mu, sum_crdMu_mul]
    by_cases hwj : w j = true
    · have hjT : j ∈ treatedSet w := mem_treatedSet.mpr hwj
      have hfw : f w = 1 := by simp [f, FiniteDesign.ind, hwj]
      have hin : ∀ A ∈ (treatedSet w).powersetCard s₁,
          ∑ B ∈ (treatedSet w)ᶜ.powersetCard s₀, (f w - Y (A ∪ B) w) ^ 2
            = ((n - K).choose s₀ : ℝ) * (if j ∈ A then (1 - c) ^ 2 else 0) := by
        intro A _
        rw [sum_congr rfl (g := fun _ => if j ∈ A then (1 - c) ^ 2 else 0), sum_const,
          card_powersetCard, hC, nsmul_eq_mul]
        intro B hB
        have hjB : j ∉ B := fun h => mem_compl.mp ((mem_powersetCard.mp hB).1 h) hjT
        by_cases hjA : j ∈ A
        · simp [Y, hjA, hfw]
        · simp [Y, hjA, hjB]
      rw [sum_congr rfl hin, ← Finset.mul_sum, sum_powersetCard_ite_mem _ hjT h1, hT, hfw, cK, cN]
      simp only [u, v, c]
      field_simp
      ring
    · have hjT : j ∈ (treatedSet w)ᶜ := mem_compl.mpr fun h => hwj (mem_treatedSet.mp h)
      have hfw : f w = 0 := by simp [f, FiniteDesign.ind, hwj]
      have hin : ∀ A ∈ (treatedSet w).powersetCard s₁,
          ∑ B ∈ (treatedSet w)ᶜ.powersetCard s₀, (f w - Y (A ∪ B) w) ^ 2
            = ((n - K - 1).choose (s₀ - 1) : ℝ) * c ^ 2 := by
        intro A hA
        have hjA : j ∉ A := fun h => mem_compl.mp hjT ((mem_powersetCard.mp hA).1 h)
        rw [sum_congr rfl (g := fun B => if j ∈ B then c ^ 2 else 0),
          sum_powersetCard_ite_mem _ hjT h0, hC]
        intro B _
        by_cases hjB : j ∈ B
        · simp [Y, hjB, hfw]
        · simp [Y, hjA, hjB]
      rw [sum_congr rfl hin, sum_const, card_powersetCard, hT, nsmul_eq_mul, hfw, cK, cN]
      simp only [u, v, c]
      field_simp
      ring
  -- the expectation of `njSum R f Y`
  have hEf : (crd K hK).E f = (K : ℝ) / n := crd_mean K hK j
  have hval : (crd K hK).E (njSum R f Y) = (s₁ : ℝ) * s₀ / (n * (s₁ + s₀)) := by
    rw [E_congr_of_supp (crd K hK) hpt,
      FiniteDesign.E_add, FiniteDesign.E_const, FiniteDesign.E_const_mul, hEf]
    simp only [u, v, c]
    field_simp
    ring
  -- the variance of `f`
  have hVar : (crd K hK).Var f = (K : ℝ) / n * (1 - K / n) := by
    rw [FiniteDesign.Var_ind, crd_prop_true]
  have hVpos : 0 < (crd K hK).Var f := by
    rw [hVar]
    have : (K : ℝ) / n < 1 := (div_lt_one hnr).mpr (by exact_mod_cast hKn)
    exact mul_pos (div_pos hK0 hnr) (by linarith)
  have hP := isPoincareConst_poincareGap (crd K hK) _ (gibbsKernel_nonneg R) f
  have hgap : poincareGap (crd K hK) (gibbsKernel R)
      ≤ (s₁ : ℝ) * s₀ / (n * (s₁ + s₀)) / (crd K hK).Var f := by
    rw [le_div_iff₀ hVpos]
    linarith
  refine hgap.trans (le_of_eq ?_)
  rw [hVar, hn0']
  field_simp
  ring

/-- **Prop 7, upper bound on `s_eff`.** Under the hypotheses of `poincareGap_crdRule_le`, [`s_eff
= m λ ≤ m (1/n₁ + 1/n₀)/(1/s₁ + 1/s₀)`](goal): the paper's value of `s_eff` is not exceeded. -/
theorem sEff_crdRule_le (s₁ s₀ : ℕ) (h1 : 1 ≤ s₁) (hs₁ : s₁ ≤ K) (h0 : 1 ≤ s₀)
    (hs₀ : s₀ ≤ n - K) :
    sEff (crdRule K hK s₁ s₀ hs₁ hs₀) ≤ sEffCRD n K (n - K : ℕ) s₁ s₀ := by
  unfold sEff sEffCRD
  rw [Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (poincareGap_crdRule_le s₁ s₀ h1 hs₁ h0 hs₀) (Nat.cast_nonneg n)

end CRD

/-! ### Proposition 8: the stratified coefficients -/

/-- **Prop 8, eqs. (stratified_est) and (stratified_est_MC).** For [strata `h`](hyp:H) with [`1 ≤
s₁ₕ ≤ n₁ₕ`](hyp:h1,h1') and [`1 ≤ s₀ₕ ≤ n₀ₕ`](hyp:h0,h0'), let `c_h = (1/n₁ₕ + 1/n₀ₕ)/(1/s₁ₕ +
1/s₀ₕ)`, `c = ∑_h c_h⁻¹`, `q_h = c_h⁻¹/c` and `s_eff = m/c` for [any `m > 0`](hyp:hm) (the
paper's `m = ∑_h n_h`). Then [the weight of `(f(W) − f^{(−A ⊔ B)})²` with `A ⊆ T_h`, `B ⊆ C_h`,
`(m/s_eff) q_h / (C(n₁ₕ, s₁ₕ) C(n₀ₕ, s₀ₕ))`, is `((s₁ₕ + s₀ₕ)/n_h) / (C(n₁ₕ − 1, s₁ₕ − 1)
C(n₀ₕ − 1, s₀ₕ − 1))`, and `m/s_eff = c`](goal). -/
theorem strat_coef {H : Type*} [Fintype H] (n₁ n₀ s₁ s₀ : H → ℕ) (h1 : ∀ h, 1 ≤ s₁ h)
    (h1' : ∀ h, s₁ h ≤ n₁ h) (h0 : ∀ h, 1 ≤ s₀ h) (h0' : ∀ h, s₀ h ≤ n₀ h) {m : ℝ} (hm : 0 < m)
    (h : H) :
    let c : H → ℝ := fun h => (1 / (n₁ h : ℝ) + 1 / n₀ h) / (1 / (s₁ h : ℝ) + 1 / s₀ h)
    let cTot : ℝ := ∑ h, (c h)⁻¹
    let q : H → ℝ := fun h => (c h)⁻¹ / cTot
    let sEffStrat : ℝ := m / cTot
    m / sEffStrat * q h * (1 / (((n₁ h).choose (s₁ h) : ℝ) * (n₀ h).choose (s₀ h)))
        = ((s₁ h : ℝ) + s₀ h) / (n₁ h + n₀ h)
          * (1 / (((n₁ h - 1).choose (s₁ h - 1) : ℝ) * (n₀ h - 1).choose (s₀ h - 1)))
      ∧ m / sEffStrat = cTot := by
  intro c cTot q sEffStrat
  have hc : ∀ h, 0 < c h := by
    intro h
    have a1 : (0 : ℝ) < n₁ h := by exact_mod_cast (h1 h).trans (h1' h)
    have a0 : (0 : ℝ) < n₀ h := by exact_mod_cast (h0 h).trans (h0' h)
    have b1 : (0 : ℝ) < s₁ h := by exact_mod_cast h1 h
    have b0 : (0 : ℝ) < s₀ h := by exact_mod_cast h0 h
    simp only [c]
    positivity
  have hcT : 0 < cTot := Finset.sum_pos (fun h _ => inv_pos.mpr (hc h)) ⟨h, mem_univ h⟩
  have hms : m / sEffStrat = cTot := by
    simp only [sEffStrat]
    field_simp
  refine ⟨?_, hms⟩
  have hq : cTot * q h = (1 / (s₁ h : ℝ) + 1 / s₀ h) / (1 / (n₁ h : ℝ) + 1 / n₀ h) := by
    simp only [q, c]
    rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self hcT.ne', mul_one, inv_div]
  rw [hms, hq]
  exact crd_coef (h1 h) (h1' h) (h0 h) (h0' h)

end NeymanJackknife
end ExperimentLib
