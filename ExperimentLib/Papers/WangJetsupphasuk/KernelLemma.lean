/-
Wang & Jetsupphasuk (arXiv:2106.15074v5): Lemma B.2 is false. See
`docs/notes/wang-jetsupphasuk-proof-check.md`.

The lemma says that `(1/N) ∑_i ∑_{j : d_ij ≤ d̄} κ_i [Z_i Y_i − E(Z_i Y_i)] → 0` for bounded weights
`κ_i`. Both examples have one period, independent fair coins, `Y_i = 1`, no confounder, and
`Ω_j(0) = {j}`, so Assumptions 1 to 6 hold under every reading; the coordinate used is that of the
regressor `A_i`, for which `Z_i Y_i = A_i`.

* `star_stat`: a star with bandwidth 1 and `κ` the indicator of the center. The statistic is
  `A_center − 1/2`, which is `± 1/2` for every `N`, and `M_N(1, 1) ≤ 3`, `M_N(1, 2) ≤ N + 4`.
* `block_var`: `n` blocks of `n` units and `κ_i = 1`. The statistic has variance `1/4` for every
  `n`, and `M_N(d̄, 1) = √N`, for every bandwidth `1 ≤ d̄ < N`.
-/
module

public import ExperimentLib.Papers.WangJetsupphasuk.HubLimit
public import Causalean.Experimentation.DesignBased.ProductVariance
public import Causalean.Experimentation.DesignBased.InProb

@[expose] public section

open scoped BigOperators Classical Topology
open Finset Filter
open Causalean.Experimentation.DesignBased Causalean.Experimentation.DesignBased.FiniteDesign

namespace ExperimentLib
namespace WangJetsupphasuk

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The [fair coin](goal). -/
noncomputable def fairCoin : FiniteDesign Bool := coinDesign (1 / 2) (by norm_num) (by norm_num)

/-- [Independent fair coins](goal) over one period. -/
noncomputable def fairHist (U : Type*) [Fintype U] [DecidableEq U] :
    FiniteDesign (U → Fin 1 → Bool) :=
  (prodDesign fun _ : U => fairCoin).map fun z j _ => z j

/-- The [constant outcome `1`](goal). -/
def oneY : U → (U → Fin 1 → Bool) → ℝ := fun _ _ => 1

/-- [No confounder](goal). -/
def noL : U → Fin 1 → (U → Fin 1 → Bool) → Unit := fun _ _ _ => ()

lemma fairHist_E (f : (U → Fin 1 → Bool) → ℝ) :
    (fairHist U).E f = (prodDesign fun _ : U => fairCoin).E (fun z => f fun j _ => z j) :=
  FiniteDesign.E_map _ _ _

lemma fairHist_condP {ν : Type*} (V : (U → Fin 1 → Bool) → ν) (hV : ∀ ω ω', V ω = V ω') (j : U)
    (t : Fin 1) (z : Bool) (ω : U → Fin 1 → Bool) (hp : (fairHist U).p ω ≠ 0) :
    condP (fairHist U) (fun w => w j t) z V ω = 1 / 2 := by
  refine condP_eq_of_kernel _ _ _ (fun _ _ => 1 / 2) (fun z v => ?_) z hp
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ ω, pInd (V ω = v) = c := ⟨pInd (V ω = v), fun ω' => by rw [hV ω' ω]⟩
  simp only [hc, FiniteDesign.E_const]
  rw [FiniteDesign.E_const_mul, fairHist_E,
    FiniteDesign.E_prod_apply (fun _ : U => fairCoin) j (fun c => pInd (c = z)), fairCoin,
    coinDesign_E]
  cases z <;> simp [pInd] <;> ring

lemma obsPast_noL (j : U) (t : Fin 1) (ω ω' : U → Fin 1 → Bool) :
    obsPast noL j t ω = obsPast noL j t ω' :=
  Prod.ext (funext fun s => absurd s.2 (by omega)) rfl

/-- [**Assumptions 1 to 5 hold**](goal) for independent fair coins and constant outcomes, for any
[proximity metric](hyp:dist), with `θ = 0`. -/
theorem fair_assumptions (dist : U → U → ℕ) :
    SeqExchangeable (fairHist U) noL oneY ∧ PositivityWith (fairHist U) noL (1 / 2)
      ∧ NoAnticipation (noL (U := U)) ∧ ANI (fairHist U) oneY dist (fun _ => 0)
      ∧ BoundedPO (oneY (U := U)) 1 := by
  refine ⟨fun i j t a => ?_, fun j t ω hp => ?_, fun _ _ _ _ _ => rfl, fun i p => ?_, fun i ω => ?_⟩
  · refine condIndep_of_kernel _ _ _ _ (fun _ _ => 1 / 2) fun g z v => ?_
    obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ ω, pInd (obsPast (noL (U := U)) j t ω = v) = c :=
      ⟨pInd (obsPast (noL (U := U)) j t (fun _ _ => false) = v), fun ω => by
        rw [obsPast_noL j t ω]⟩
    have ht : ¬ (t.val + 1 < 1) := by omega
    simp only [hc, oneY, ht, dite_false, FiniteDesign.E_const]
    rw [FiniteDesign.E_const_mul, fairHist_E,
      FiniteDesign.E_prod_apply (fun _ : U => fairCoin) j (fun c => pInd (c = z)), fairCoin,
      coinDesign_E]
    cases z <;> simp [pInd] <;> ring
  · rw [fairHist_condP _ (obsPast_noL j t) j t true ω hp]; norm_num
  · simp [oneY]
  · simp [oneY]

/-- [The stabilized weights are one](goal). -/
lemma fair_stabW (j : U) (ω : U → Fin 1 → Bool) (hp : (fairHist U).p ω ≠ 0) :
    stabW (fairHist U) noL j ω = 1 := by
  unfold stabW pscore
  simp only [fairHist_condP _ (obsPast_noL j _) j _ _ ω hp]
  rw [Finset.prod_congr rfl fun t _ => fairHist_condP
    (fun w (s : {s : Fin 1 // s < t}) => w j s)
    (fun ω ω' => funext fun s => absurd s.2 (by omega)) j t (ω j t) ω hp]
  simp

/-- The [coordinate of `Z_i(0)Y_i` for the regressor `A_i`](goal): `w_i A_i Y_i`. -/
noncomputable def zyA (i : U) (ω : U → Fin 1 → Bool) : ℝ :=
  stabW (fairHist U) noL i ω * bv (ω i 0) * oneY i ω

/-- The [statistic of Lemma B.2](goal), `(1/N) ∑_i ∑_{j : d_ij ≤ d̄} κ_i [X_i − E X_i]`, for [a
design](hyp:D), [a proximity metric](hyp:dist), [a bandwidth](hyp:b), [weights](hyp:κ), and
[summands](hyp:X). -/
noncomputable def kernelStat {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (dist : U → U → ℕ) (b : ℕ)
    (κ : U → ℝ) (X : U → Ω → ℝ) (ω : Ω) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, ∑ _j ∈ univ.filter (fun j => dist i j ≤ b),
    κ i * (X i ω - D.E (X i))

lemma zyA_eq (i : U) {ω : U → Fin 1 → Bool} (hp : (fairHist U).p ω ≠ 0) :
    zyA i ω = bv (ω i 0) := by
  rw [zyA, fair_stabW i ω hp, oneY, one_mul, mul_one]

lemma E_zyA (i : U) : (fairHist U).E (zyA i) = 1 / 2 := by
  have h : (fairHist U).E (zyA i) = (fairHist U).E (fun ω => bv (ω i 0)) := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hp : (fairHist U).p ω = 0
    · simp [hp]
    · rw [zyA_eq i hp]
  rw [h, fairHist_E, FiniteDesign.E_prod_apply (fun _ : U => fairCoin) i bv, fairCoin, coinDesign_E]
  simp [bv]

/-- The statistic as a weighted sum of centred coins. -/
lemma kernelStat_eq (dist : U → U → ℕ) (b : ℕ) (κ : U → ℝ) {ω : U → Fin 1 → Bool}
    (hp : (fairHist U).p ω ≠ 0) :
    kernelStat (fairHist U) dist b κ zyA ω = ∑ i, ((univ.filter fun j => dist i j ≤ b).card : ℝ)
      * κ i / (Fintype.card U : ℝ) * (bv (ω i 0) - 1 / 2) := by
  unfold kernelStat
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul, E_zyA, zyA_eq i hp]
  ring

/-! ### The star -/

/-- The [path metric of a star](goal) with center `none`. -/
def starDist (n : ℕ) (i j : Option (Fin n)) : ℕ :=
  if i = j then 0 else if i = none ∨ j = none then 1 else 2

/-- **Lemma B.2 is false.** For independent coins on a star with bandwidth 1 and weights
`κ_i = 1{i = center}`, [the statistic is at least `1/2` in absolute value with probability one,
for every number of leaves, while `M_N(1, 1) ≤ 3` and `M_N(1, 2) ≤ N + 4`](goal), as the conditions
of Theorem 2 require. -/
theorem star_stat (n : ℕ) :
    (fairHist (Option (Fin n))).Pr (fun ω => 1 / 2 ≤
        |kernelStat (fairHist (Option (Fin n))) (starDist n) 1 (fun i => if i = none then 1 else 0)
          zyA ω|) = 1
      ∧ nbhdMoment (starDist n) 1 1 ≤ 3
      ∧ nbhdMoment (starDist n) 1 2 ≤ (Fintype.card (Option (Fin n)) : ℝ) + 4 := by
  have hN : (Fintype.card (Option (Fin n)) : ℝ) = n + 1 := by simp
  have hN0 : (0 : ℝ) < n + 1 := by positivity
  have hc : (univ.filter fun j => starDist n none j ≤ 1) = univ := by
    refine Finset.filter_true_of_mem fun j _ => ?_
    unfold starDist; split_ifs <;> simp_all
  have hl : ∀ i : Fin n, ((univ.filter fun j => starDist n (some i) j ≤ 1).card : ℝ) ≤ 2 := by
    intro i
    have : (univ.filter fun j => starDist n (some i) j ≤ 1) ⊆ {none, some i} := by
      intro j hj
      have hj' := (Finset.mem_filter.1 hj).2
      unfold starDist at hj'
      split_ifs at hj' with h1 h2
      · simp [← h1]
      · have : j = none := by simpa using h2
        simp [this]
      · omega
    exact_mod_cast (Finset.card_le_card this).trans Finset.card_le_two
  refine ⟨?_, ?_, ?_⟩
  · refine Eq.trans (b := (fairHist (Option (Fin n))).E fun _ => 1) ?_ (FiniteDesign.E_const _ _)
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hp : (fairHist (Option (Fin n))).p ω = 0
    · simp [hp]
    · congr 1
      have hs : kernelStat (fairHist (Option (Fin n))) (starDist n) 1
          (fun i => if i = none then 1 else 0) zyA ω = bv (ω none 0) - 1 / 2 := by
        rw [kernelStat_eq _ _ _ hp, Fintype.sum_option]
        simp only [hc, Finset.card_univ, if_true, reduceCtorEq, if_false, mul_zero, zero_div,
          zero_mul, Finset.sum_const_zero, add_zero, mul_one]
        rw [div_self (by rw [hN]; exact hN0.ne'), one_mul]
      unfold FiniteDesign.ind
      beta_reduce
      rw [hs, if_pos]
      unfold bv
      split_ifs <;> norm_num
  · unfold nbhdMoment
    rw [one_div, inv_mul_le_iff₀ (by rw [hN]; exact hN0), Fintype.sum_option, hc, Finset.card_univ,
      hN]
    have := Finset.sum_le_sum fun (i : Fin n) (_ : i ∈ univ) => hl i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    simp only [pow_one]
    linarith
  · unfold nbhdMoment
    rw [one_div, inv_mul_le_iff₀ (by rw [hN]; exact hN0), Fintype.sum_option, hc, Finset.card_univ,
      hN]
    have := Finset.sum_le_sum fun (i : Fin n) (_ : i ∈ univ) =>
      pow_le_pow_left₀ (by positivity) (hl i) 2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    nlinarith

/-- [Hence the statistic of Lemma B.2 does not converge to zero in probability](goal). -/
theorem star_not_tendsto : ¬ TendstoInProb (fun n => fairHist (Option (Fin n)))
    (fun n => kernelStat (fairHist (Option (Fin n))) (starDist n) 1
      (fun i => if i = none then 1 else 0) zyA) (fun _ => 0) := by
  intro h
  have h1 := h (1 / 2) (by norm_num)
  have h2 : ∀ n, (fairHist (Option (Fin n))).Pr (fun ω => 1 / 2 ≤
      |kernelStat (fairHist (Option (Fin n))) (starDist n) 1 (fun i => if i = none then 1 else 0)
        zyA ω - 0|) = 1 := fun n => by simpa only [sub_zero] using (star_stat n).1
  simp only [h2] at h1
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

/-! ### Blocks -/

/-- The [block metric](goal): proximity 1 inside a block and `n²` across blocks. -/
def blockDist (n : ℕ) (i j : Fin n × Fin n) : ℕ :=
  if i = j then 0 else if i.1 = j.1 then 1 else n ^ 2

/-- **The block example, for every `n`.** With `n` blocks of `n` units, `N = n²`, weights
`κ_i = 1`, and [a bandwidth `1 ≤ d̄ < N`](hyp:h1,h2), [the statistic of Lemma B.2 has variance
`1/4`, and `M_N(d̄, 1) = √N`](goal). -/
theorem block_var (n b : ℕ) (hn : 0 < n) (h1 : 1 ≤ b) (h2 : b < n ^ 2) :
    (fairHist (Fin n × Fin n)).Var
        (kernelStat (fairHist (Fin n × Fin n)) (blockDist n) b (fun _ => 1) zyA) = 1 / 4
      ∧ nbhdMoment (blockDist n) b 1 = Real.sqrt (Fintype.card (Fin n × Fin n)) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hN : (Fintype.card (Fin n × Fin n) : ℝ) = (n : ℝ) ^ 2 := by simp [sq]
  have hball : ∀ i : Fin n × Fin n, ((univ.filter fun j => blockDist n i j ≤ b).card : ℝ) = n := by
    intro i
    have : (univ.filter fun j => blockDist n i j ≤ b) = ({i.1} : Finset (Fin n)) ×ˢ univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton, and_true]
      unfold blockDist
      by_cases hij : i = j
      · simp [hij]
      · by_cases hb : i.1 = j.1
        · simp [hij, hb, h1]
        · simp only [hij, hb, if_false]
          exact ⟨fun h => absurd h (by omega), fun h => absurd h.symm hb⟩
    rw [this]; simp
  constructor
  · set D := fairHist (Fin n × Fin n)
    have hsupp : ∀ ω, D.p ω ≠ 0 → kernelStat D (blockDist n) b (fun _ => 1) zyA ω
        = ∑ i, (1 / (n : ℝ)) * (bv (ω i 0) - 1 / 2) := by
      intro ω hp
      rw [kernelStat_eq _ _ _ hp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hball, hN]; field_simp
    have hEc : ∀ F G : ((Fin n × Fin n) → Fin 1 → Bool) → ℝ, (∀ ω, D.p ω ≠ 0 → F ω = G ω) →
        D.E F = D.E G := by
      intro F G h
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hp : D.p ω = 0
      · simp [hp]
      · rw [h ω hp]
    have hVc : D.Var (kernelStat D (blockDist n) b (fun _ => 1) zyA)
        = D.Var (fun ω => ∑ i, (1 / (n : ℝ)) * (bv (ω i 0) - 1 / 2)) := by
      rw [FiniteDesign.Var_eq, FiniteDesign.Var_eq, hEc _ _ hsupp,
        hEc _ _ fun ω hp => by rw [hsupp ω hp]]
    have hV : D.Var (fun ω => ∑ i, (1 / (n : ℝ)) * (bv (ω i 0) - 1 / 2))
        = (prodDesign fun _ : Fin n × Fin n => fairCoin).Var
          (fun z => ∑ i, (1 / (n : ℝ)) * (fun c => bv c - 1 / 2) (z i)) := by
      unfold FiniteDesign.Var
      rw [fairHist_E, fairHist_E]
    rw [hVc, hV, FiniteDesign.Var_prod_linear_comb (fun _ : Fin n × Fin n => fairCoin)
      (fun _ => 1 / (n : ℝ)) (fun _ c => bv c - 1 / 2)]
    have hv : fairCoin.Var (fun c => bv c - 1 / 2) = 1 / 4 := by
      rw [FiniteDesign.Var_eq, fairCoin, coinDesign_E, coinDesign_E]; norm_num [bv]
    simp only [hv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
    field_simp
  · unfold nbhdMoment
    simp only [hball, pow_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
    rw [Real.sqrt_sq (by positivity)]
    field_simp

end WangJetsupphasuk
end ExperimentLib
