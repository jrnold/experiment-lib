/-
Witness with real dependence for the repaired Proposition 6.2 (`htEffect_wald_coverage`): `n`
disjoint pairs of units, every unit treated by an independent fair coin, and each unit's exposure
the pair (own treatment, partner's treatment) in `Bool × Bool`. Outcomes are
`yᵢ(d) = 1[d = (1, 1)]`, the contrast is `d_k = (1, 1)` against `d_l = (0, 0)`.

Unlike the coin witness (`WitnessWald.lean`), a unit's exposure depends on another unit's
treatment, partners have dependent exposures, and the joint exposure probability of partners
differs from the product of the marginals: `πᵢⱼ(1, 1) = 1/4` but `πᵢ(1, 1) πⱼ(1, 1) = 1/16`
(`propPairSame_pair_mate`). Every hypothesis of the theorem holds, with `c₁ = 1`, `c₂ = 4`,
`c₃ = 16`, the same-pair dependency indicator (`m = 2`) and `N Var τ̂ = 6`.

* `pr_forall_eq_pair`: a pattern on `k` coins has probability `(1/2)^k`.
* `abs_inv_pr_le_pair`: an event of at most four coins has probability `0` or at least `1/16`.
* `depGraphIndicator_pair`: units in different pairs have independent exposure blocks.
* `card_mul_Var_htEffect_pair`: `N Var τ̂ = 6` for `n ≥ 1`.
* `htEffect_wald_coverage_pairExp`: the theorem applied along this sequence, together with the
  dependence of partners' exposures.
-/
module

public import ExperimentLib.Papers.AronowSamii.WaldInterval
public import ExperimentLib.Core.Exposure.ClusterIndicators
public import Causalean.Experimentation.DesignBased.ProductBlock

@[expose] public section

open scoped BigOperators
open Finset Filter Topology
open Causalean.Experimentation.DesignBased
open Causalean.Experimentation.ExposureMappingInterference

namespace ExperimentLib.Witness.AronowSamii

/-- The [units of the pair experiment](goal): member `b` of [pair `k < n`](hyp:n). -/
abbrev PairUnit (n : ℕ) := Fin n × Bool

/-- The [fair-coin design on the `2n` units](goal) of [`n` pairs](hyp:n). -/
noncomputable abbrev pairCoins (n : ℕ) : FiniteDesign (PairUnit n → Bool) :=
  design (C := PairUnit n) (1 / 2) (by norm_num) (by norm_num)

/-- The [partner](goal) of [unit `i`](hyp:i): the other member of its pair. -/
def pairMate {n : ℕ} (i : PairUnit n) : PairUnit n := (i.1, !i.2)

lemma pairMate_ne {n : ℕ} (i : PairUnit n) : pairMate i ≠ i := by
  intro h
  have := congrArg Prod.snd h
  simp [pairMate] at this

/-- The [exposure](goal) of [unit `t`](hyp:t) at [the assignment `z`](hyp:z): its own treatment
and its partner's. -/
def pairExpo {n : ℕ} (z : PairUnit n → Bool) (t : PairUnit n) : Bool × Bool :=
  (z t, z (pairMate t))

/-- The [pair experiment](goal) on [`n` pairs](hyp:n): fair coins, exposure (own treatment,
partner's treatment), outcomes `yᵢ(d) = 1[d = (1, 1)]`. -/
noncomputable abbrev pairExp (n : ℕ) : Experiment where
  Ω := PairUnit n → Bool
  ι := PairUnit n
  Θ := PairUnit n
  Δ := Bool × Bool
  D := pairCoins n
  y _ d := if d = (true, true) then 1 else 0
  f := pairExpo
  θ := id

/-! ### Probabilities of coin patterns -/

/-- [A pattern on the coins of `S`](hyp:S,a) has [probability `(1/2)^|S|`](goal). -/
lemma pr_forall_eq_pair (n : ℕ) (S : Finset (PairUnit n)) (a : PairUnit n → Bool) :
    (pairCoins n).Pr (fun z => ∀ c ∈ S, z c = a c) = (1 / 2) ^ S.card := by
  have h := E_prod_coords (C := PairUnit n) (1 / 2) (by norm_num) (by norm_num)
    (fun c b => if c ∈ S then (if b = a c then (1 : ℝ) else 0) else 1)
  unfold FiniteDesign.Pr
  rw [(pairCoins n).E_congr (Y := fun z => ∏ c, (fun c b => if c ∈ S then
      (if b = a c then (1 : ℝ) else 0) else 1) c (z c)) fun z => ?_, h]
  · rw [Finset.prod_congr rfl (g := fun c => if c ∈ S then (1 / 2 : ℝ) else 1) fun c _ => by
      by_cases hc : c ∈ S <;> cases a c <;> simp [hc]; norm_num]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  · unfold FiniteDesign.ind
    split_ifs with hz
    · exact (Finset.prod_eq_one fun c _ => by by_cases hc : c ∈ S <;> simp [hc, hz]).symm
    · push Not at hz
      obtain ⟨c, hc, hne⟩ := hz
      exact (Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hc, hne])).symm

/-- An event determined by [the coins of `S`, at most four of them](hyp:S,hS,hA) has
probability `0` or at least `1/16`, so [`|1/P(A)| ≤ 16`](goal). -/
lemma abs_inv_pr_le_pair (n : ℕ) (S : Finset (PairUnit n)) (hS : S.card ≤ 4)
    (A : (PairUnit n → Bool) → Prop) [DecidablePred A]
    (hA : ∀ z z', (∀ c ∈ S, z c = z' c) → (A z ↔ A z')) :
    |1 / (pairCoins n).Pr A| ≤ 16 := by
  by_cases hne : ∃ z, A z
  · obtain ⟨z₀, h₀⟩ := hne
    have hge : (1 / 2 : ℝ) ^ S.card ≤ (pairCoins n).Pr A := by
      rw [← pr_forall_eq_pair n S z₀]
      exact FiniteDesign.Pr_mono _ _ _ fun z hz => (hA z z₀ hz).mpr h₀
    have h16 : (1 / 16 : ℝ) ≤ (1 / 2) ^ S.card :=
      calc (1 / 16 : ℝ) = (1 / 2) ^ 4 := by norm_num
        _ ≤ (1 / 2) ^ S.card := pow_le_pow_of_le_one (by norm_num) (by norm_num) hS
    have hpos : 0 < (pairCoins n).Pr A := by linarith
    rw [abs_of_pos (one_div_pos.mpr hpos), div_le_iff₀ hpos]
    linarith
  · push Not at hne
    have h0 : (pairCoins n).Pr A = 0 := by
      unfold FiniteDesign.Pr FiniteDesign.E FiniteDesign.ind
      exact Finset.sum_eq_zero fun z _ => by simp [hne z]
    rw [h0]
    norm_num

lemma propPairCross_pair (n : ℕ) (i j : PairUnit n) (a b : Bool × Bool) :
    propPairCross (pairCoins n) pairExpo id i j a b
      = (pairCoins n).Pr (fun z => pairExpo z i = a ∧ pairExpo z j = b) := by
  unfold propPairCross FiniteDesign.Pr
  refine (pairCoins n).E_congr fun z => ?_
  unfold expoInd FiniteDesign.ind expo
  by_cases h1 : pairExpo z i = a <;> by_cases h2 : pairExpo z j = b <;> simp [h1, h2]

/-- Every [joint exposure probability](goal) of the pair experiment, same or cross condition, is
`0` or at least `1/16`: [`|1/πᵢⱼ(a, b)| ≤ 16`](goal). -/
lemma abs_inv_propPairCross_pair_le (n : ℕ) (i j : PairUnit n) (a b : Bool × Bool) :
    |1 / propPairCross (pairCoins n) pairExpo id i j a b| ≤ 16 := by
  rw [propPairCross_pair]
  refine abs_inv_pr_le_pair n {i, pairMate i, j, pairMate j} Finset.card_le_four _
    fun z z' h => ?_
  unfold pairExpo
  rw [h i (by simp), h (pairMate i) (by simp), h j (by simp), h (pairMate j) (by simp)]

/-- Each [exposure probability](goal) of the pair experiment is [`πᵢ(d) = 1/4`](goal). -/
lemma prop_pair (n : ℕ) (i : PairUnit n) (d : Bool × Bool) :
    prop (pairCoins n) pairExpo id i d = 1 / 4 := by
  unfold prop
  have hc : ({i, pairMate i} : Finset (PairUnit n)).card = 2 :=
    Finset.card_pair (pairMate_ne i).symm
  rw [(pairCoins n).Pr_congr _ (fun z => ∀ c ∈ ({i, pairMate i} : Finset (PairUnit n)),
      z c = (fun c => if c = i then d.1 else d.2) c) fun z => ?_, pr_forall_eq_pair, hc]
  · norm_num
  · have hm : pairMate i ≠ i := pairMate_ne i
    obtain ⟨d1, d2⟩ := d
    simp only [expo, id, pairExpo, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, hm, ite_false, ite_true, Prod.mk.injEq]

/-- **Partners' exposures are dependent.** For [the two members of pair `k`](hyp:k), the joint
probability of exposure `(1, 1)` is [`πᵢⱼ = 1/4`, while `πᵢπⱼ = 1/16`](goal). -/
theorem propPairSame_pair_mate (n : ℕ) (k : Fin n) :
    propPairSame (pairCoins n) pairExpo id (k, true) (k, false) (true, true) = 1 / 4
      ∧ prop (pairCoins n) pairExpo id (k, true) (true, true)
          * prop (pairCoins n) pairExpo id (k, false) (true, true) = 1 / 16 := by
  refine ⟨?_, by rw [prop_pair, prop_pair]; norm_num⟩
  change propPairCross (pairCoins n) pairExpo id (k, true) (k, false) (true, true) (true, true)
    = 1 / 4
  have hc : ({(k, true), (k, false)} : Finset (PairUnit n)).card = 2 :=
    Finset.card_pair (by simp)
  rw [propPairCross_pair, (pairCoins n).Pr_congr _ (fun z => ∀ c ∈ ({(k, true), (k, false)} :
      Finset (PairUnit n)), z c = (fun _ => true) c) fun z => ?_, pr_forall_eq_pair, hc]
  · norm_num
  · simp only [pairExpo, pairMate, Bool.not_true, Bool.not_false, Prod.mk.injEq,
      Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    tauto

/-! ### Condition 5: the same-pair dependency indicator -/

/-- Units in [different pairs](hyp:Γ1,Γ2) have [independent exposure blocks](goal) under the
fair-coin design, so "same pair" is a dependency indicator. -/
theorem depGraphIndicator_pair (n : ℕ) :
    DepGraphIndicator (pairCoins n) (expo pairExpo id) (fun i j => i.1 = j.1) := by
  intro Γ1 Γ2 _ hno a b
  let A : Finset (PairUnit n) := univ.filter fun c => ∃ i ∈ Γ1, i.1 = c.1
  have hmul := FiniteDesign.E_prod_block_mul
    (fun _ : PairUnit n => coinDesign (1 / 2 : ℝ) (by norm_num) (by norm_num)) A
    (FiniteDesign.ind fun z => ∀ i ∈ Γ1, expo pairExpo id i z = a i)
    (FiniteDesign.ind fun z => ∀ j ∈ Γ2, expo pairExpo id j z = b j)
    (fun w w' h => by
      have e : ∀ i ∈ Γ1, expo pairExpo id i w = expo pairExpo id i w' := fun i hi => by
        simp only [expo, id, pairExpo]
        rw [h i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi, rfl⟩),
          h (pairMate i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi, rfl⟩)]
      unfold FiniteDesign.ind
      have : (∀ i ∈ Γ1, expo pairExpo id i w = a i) ↔ (∀ i ∈ Γ1, expo pairExpo id i w' = a i) :=
        ⟨fun hw i hi => (e i hi) ▸ hw i hi, fun hw i hi => (e i hi).symm ▸ hw i hi⟩
      simp only [this])
    (fun w w' h => by
      have hout : ∀ j ∈ Γ2, ∀ c : PairUnit n, c.1 = j.1 → c ∉ A := fun j hj c hc hcA => by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hcA
        obtain ⟨i, hi, hic⟩ := hcA
        exact (hno i hi j hj).1 (hic.trans hc)
      have e : ∀ j ∈ Γ2, expo pairExpo id j w = expo pairExpo id j w' := fun j hj => by
        simp only [expo, id, pairExpo]
        rw [h j (hout j hj j rfl), h (pairMate j) (hout j hj _ rfl)]
      unfold FiniteDesign.ind
      have : (∀ j ∈ Γ2, expo pairExpo id j w = b j) ↔ (∀ j ∈ Γ2, expo pairExpo id j w' = b j) :=
        ⟨fun hw j hj => (e j hj) ▸ hw j hj, fun hw j hj => (e j hj).symm ▸ hw j hj⟩
      simp only [this])
  unfold FiniteDesign.Pr
  rw [(pairCoins n).E_congr (Y := fun w =>
      FiniteDesign.ind (fun z => ∀ i ∈ Γ1, expo pairExpo id i z = a i) w
        * FiniteDesign.ind (fun z => ∀ j ∈ Γ2, expo pairExpo id j z = b j) w) fun z => by
      unfold FiniteDesign.ind
      split_ifs <;> simp_all]
  refine hmul.trans ?_
  congr 1 <;> exact (pairCoins n).E_congr fun z => by
    unfold FiniteDesign.ind
    split_ifs <;> rfl

lemma card_filter_samePair_le (n : ℕ) (i : PairUnit n) :
    (univ.filter fun j : PairUnit n => i.1 = j.1).card ≤ 2 := by
  refine (Finset.card_le_card fun j hj => ?_).trans
    (Finset.card_le_two (a := (i.1, true)) (b := (i.1, false)))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  obtain ⟨j1, j2⟩ := j
  cases j2 <;> simp [hj]

/-! ### The variance -/

/-- [Pair `k`'s indicator](goal) that both members are treated, at [assignment `z`](hyp:k,z). -/
noncomputable def bothTreated {n : ℕ} (k : Fin n) : (PairUnit n → Bool) → ℝ :=
  expoInd pairExpo id (k, true) (true, true)

lemma bothTreated_dep {n : ℕ} (k : Fin n) (w w' : PairUnit n → Bool)
    (h : ∀ c ∈ ({(k, true), (k, false)} : Finset (PairUnit n)), w c = w' c) :
    bothTreated k w = bothTreated k w' := by
  unfold bothTreated expoInd FiniteDesign.ind expo
  simp only [id, pairExpo, pairMate, Bool.not_true]
  rw [h (k, true) (by simp), h (k, false) (by simp)]

lemma cov_bothTreated (n : ℕ) (k l : Fin n) :
    (pairCoins n).Cov (bothTreated k) (bothTreated l) = if k = l then (3 / 16 : ℝ) else 0 := by
  split_ifs with h
  · subst h
    rw [FiniteDesign.Cov_self]
    unfold bothTreated expoInd
    rw [FiniteDesign.Var_ind]
    change prop (pairCoins n) pairExpo id (k, true) (true, true)
      * (1 - prop (pairCoins n) pairExpo id (k, true) (true, true)) = _
    rw [prop_pair]
    norm_num
  · have hd : Disjoint ({(k, true), (k, false)} : Finset (PairUnit n)) {(l, true), (l, false)} := by
      simp [Ne.symm h]
    unfold pairCoins design clusterDesign bernoulliDesign
    exact FiniteDesign.Cov_prod_disjoint_zero _ _ _ hd _ _ (bothTreated_dep k)
      (bothTreated_dep l)

lemma expoInd_pair_mate {n : ℕ} (k : Fin n) (z : PairUnit n → Bool) :
    expoInd pairExpo id (k, false) (true, true) z = bothTreated k z := by
  unfold bothTreated expoInd FiniteDesign.ind expo
  simp only [id, pairExpo, pairMate, Bool.not_true, Bool.not_false, Prod.mk.injEq]
  by_cases h1 : z (k, true) <;> by_cases h2 : z (k, false) <;> simp [h1, h2]

lemma card_pairUnit (n : ℕ) : Fintype.card (PairUnit n) = 2 * n := by
  simp [Fintype.card_prod, Fintype.card_fin, mul_comm]

/-- On [`n ≥ 1` pairs](hyp:hn), [the contrast estimator is `(4/n) ∑ₖ 1[pair k both treated]`
](goal). -/
lemma htEffect_pair (n : ℕ) (hn : 1 ≤ n) (z : PairUnit n → Bool) :
    htEffect (pairExp n).D (pairExp n).y (pairExp n).f (pairExp n).θ (true, true) (false, false) z
      = ∑ k : Fin n, (4 / n : ℝ) * bothTreated k z := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  change htMean (pairCoins n) (fun _ d => if d = (true, true) then (1 : ℝ) else 0) pairExpo id
      (true, true) z
    - htMean (pairCoins n) (fun _ d => if d = (true, true) then (1 : ℝ) else 0) pairExpo id
      (false, false) z = _
  unfold htMean
  rw [htTotal_eq, htTotal_eq, card_pairUnit]
  simp only [prop_pair, ite_true, show ((false, false) : Bool × Bool) ≠ (true, true) by decide,
    ite_false, mul_zero, zero_div, Finset.sum_const_zero, Fintype.sum_prod_type,
    Fintype.sum_bool, expoInd_pair_mate]
  unfold bothTreated
  simp only [sub_zero, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  field_simp
  ring

/-- [`N Var τ̂ = 6`](goal) for the pair experiment on [`n ≥ 1` pairs](hyp:hn). -/
theorem card_mul_Var_htEffect_pair (n : ℕ) (hn : 1 ≤ n) :
    ((pairExp n).N : ℝ) * (pairExp n).D.Var
      (htEffect (pairExp n).D (pairExp n).y (pairExp n).f (pairExp n).θ (true, true)
        (false, false)) = 6 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [(pairExp n).D.Var_congr (htEffect_pair n hn)]
  change ((Fintype.card (PairUnit n) : ℕ) : ℝ) * (pairCoins n).Var
    (fun z => ∑ k ∈ Finset.univ, (fun _ => (4 / n : ℝ)) k * bothTreated k z) = 6
  rw [FiniteDesign.Var_linear_comb, card_pairUnit]
  simp only [cov_bothTreated, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-! ### The witness -/

open Classical in
/-- **`htEffect_wald_coverage` holds under real dependence.** On `n` disjoint pairs with fair
coins, [partners' exposures are dependent (`πᵢⱼ = 1/4 ≠ 1/16 = πᵢπⱼ`)](goal), and every
hypothesis of the repaired Proposition 6.2 holds, so for [`z ≥ 0` with `Φ(z) = 1 − α/2`
](hyp:α,z,hz0,hz) [the Wald interval `τ̂ ± z √V̂` covers `τ = 1` with liminf probability at least
`1 − α`](goal). -/
theorem htEffect_wald_coverage_pairExp (α z : ℝ) (hz0 : 0 ≤ z)
    (hz : stdNormalCdf z = 1 - α / 2) :
    (∀ n (k : Fin n),
      propPairSame (pairExp n).D (pairExp n).f (pairExp n).θ (k, true) (k, false) (true, true)
        ≠ prop (pairExp n).D (pairExp n).f (pairExp n).θ (k, true) (true, true)
          * prop (pairExp n).D (pairExp n).f (pairExp n).θ (k, false) (true, true))
    ∧ 1 - α ≤ liminf (fun n => (pairExp n).D.Pr (fun ω =>
      |tauTrue (pairExp n).y (true, true) (false, false)
          - htEffect (pairExp n).D (pairExp n).y (pairExp n).f (pairExp n).θ (true, true)
            (false, false) ω|
        ≤ z * Real.sqrt (htEffectVarEstA (pairExp n).D (pairExp n).y (pairExp n).f
          (pairExp n).θ (true, true) (false, false) ω))) atTop := by
  refine ⟨fun n k => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := propPairSame_pair_mate n k
    change propPairSame (pairCoins n) pairExpo id (k, true) (k, false) (true, true)
      ≠ prop (pairCoins n) pairExpo id (k, true) (true, true)
        * prop (pairCoins n) pairExpo id (k, false) (true, true)
    rw [h1, h2]
    norm_num
  · exact htEffect_wald_coverage pairExp (fun _ => (true, true)) (fun _ => (false, false))
      (fun _ => by simp)
      (fun n i => by change prop (pairCoins n) pairExpo id i _ ≠ 0; rw [prop_pair]; norm_num)
      (fun n i => by change prop (pairCoins n) pairExpo id i _ ≠ 0; rw [prop_pair]; norm_num)
      (c1 := 1) (c2 := 4) (c3 := 16) zero_le_one (by norm_num) (by norm_num)
      (fun n i d => by change |(if d = (true, true) then (1 : ℝ) else 0)| ≤ 1; split_ifs <;> simp)
      (fun n i d => by
        change |1 / prop (pairCoins n) pairExpo id i d| ≤ 4; rw [prop_pair]; norm_num)
      (fun n i j => abs_inv_propPairCross_pair_le n i j _ _)
      (fun n i j => abs_inv_propPairCross_pair_le n i j _ _)
      (fun n i j => abs_inv_propPairCross_pair_le n i j _ _)
      (fun _ i j => i.1 = j.1) (fun _ _ _ h => h.symm) 2
      (fun n i => by convert card_filter_samePair_le n i)
      (fun n => depGraphIndicator_pair n)
      (by
        change Tendsto (fun n => Fintype.card (PairUnit n)) atTop atTop
        simp only [card_pairUnit]
        exact tendsto_atTop_mono (fun n => show n ≤ 2 * n by omega) tendsto_id)
      (show (0 : ℝ) < 6 by norm_num)
      (tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn =>
        (card_mul_Var_htEffect_pair n hn).symm))
      α z hz0 hz

end ExperimentLib.Witness.AronowSamii
