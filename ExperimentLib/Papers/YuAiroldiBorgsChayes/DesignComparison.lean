/-
Yu, Airoldi, Borgs & Chayes (arXiv:2205.12803v2), §8.0.2: the claim that, when `d_max` is constant
and the number of clusters `T` is of smaller order than `n`, the variance under cluster
randomization is larger than under complete randomization.

The claim is false. Take `T` clusters, each made of `m` pairs, where the two units of a pair have
direct effects `1` and `−1` and affect each other by `g` (`pairθ`). The influences are `g + 1` and
`g − 1`, so every cluster has the same average influence `g`.

* `var_pair_clusterRD`: the cluster-randomized variance is `0`, for all `T ≥ 2` and `m ≥ 1`.
* `var_pair_crd`: at the same treated fraction `p = k/T` the completely randomized variance is
  `(1 − p)/(p(n − 1))`, `n = 2mT`, which is positive for `0 < k < T`.
* `clusterRD_larger_false`: along `T = 2(s + 1)`, `m = s + 1`, `p = 1/2`, the out-degree is at most
  one and `T/n → 0`, so the hypotheses of the claim hold, and the cluster variance is smaller at
  every `s`. With `g = 0` there are no edges; with `g ≠ 0` every out-degree is exactly one.

The paper's next sentences say that evening out the average influence across clusters lowers the
variance, but they present it as useful when `d_max` is large. The example shows that it works with
constant `d_max` too.
-/
module

public import ExperimentLib.Papers.YuAiroldiBorgsChayes.VarianceBounds
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open scoped BigOperators Topology
open Finset Filter Causalean.Experimentation.DesignBased

set_option linter.unusedSectionVars false

namespace YuAiroldiBorgsChayes

/-- [Units in `T` clusters of `m` pairs](goal): cluster, pair, and member of the pair. -/
abbrev PairU (T m : ℕ) : Type := Fin T × Fin m × Bool

/-- The [other member](goal) of [unit `i`](hyp:i)'s pair. -/
def partner {T m : ℕ} (i : PairU T m) : PairU T m := (i.1, i.2.1, !i.2.2)

/-- The [pair example](goal): no baselines, direct effects `1` and `−1` in each pair, and [effect
`g`](hyp:g) of each unit on its partner. -/
def pairθ (T m : ℕ) (g : ℝ) : Params (PairU T m) where
  α := fun _ => 0
  β := fun i => if i.2.2 then 1 else -1
  γ := fun i j => if j = partner i then g else 0

lemma card_PairU (T m : ℕ) : Fintype.card (PairU T m) = T * (m * 2) := by simp [PairU]

lemma influence_pair (T m : ℕ) (g : ℝ) (i : PairU T m) :
    (pairθ T m g).β i + ∑ j, (pairθ T m g).γ i j = (if i.2.2 then 1 else -1) + g := by
  simp [pairθ]

/-- The example has [effects bounded by `max 1 |g|`, no self-edges, and out-degree at most one,
exactly one when `g ≠ 0`](goal). -/
theorem pairθ_spec (T m : ℕ) (g : ℝ) :
    (∀ i, |(pairθ T m g).β i| ≤ max 1 |g|) ∧ (∀ i j, |(pairθ T m g).γ i j| ≤ max 1 |g|) ∧
      (∀ i, (pairθ T m g).γ i i = 0) ∧ (∀ i, outDeg (pairθ T m g) i ≤ 1) ∧
      (g ≠ 0 → ∀ i, outDeg (pairθ T m g) i = 1) := by
  have hne : ∀ i : PairU T m, i ≠ partner i := by
    rintro ⟨a, b, c⟩ h
    cases c <;> simp [partner] at h
  refine ⟨fun i => ?_, fun i j => ?_, fun i => by simp [pairθ, hne i], fun i => ?_,
    fun hg i => ?_⟩
  · simp only [pairθ]; split_ifs <;> simp
  · simp only [pairθ]; split_ifs <;> simp
  · unfold outDeg
    refine (card_le_card (t := {partner i}) fun j hj => ?_).trans (card_singleton _).le
    by_contra hn
    rw [mem_singleton] at hn
    simp [pairθ, hn] at hj
  · unfold outDeg
    rw [Finset.card_eq_one]
    exact ⟨partner i, by ext j; simp [pairθ, hg]⟩

/-- **Cluster randomization has variance zero.** In the pair example with [`T ≥ 2`
clusters](hyp:hT) of [`m ≥ 1` pairs](hyp:hm), of which [`0 < k ≤ T` are treated](hyp:hk,hk0), [the
variance of the simple estimator is `0`](goal). -/
theorem var_pair_clusterRD {T m : ℕ} (hT : 2 ≤ T) (hm : 0 < m) (k : ℕ)
    (hk : k ≤ Fintype.card (Fin T)) (hk0 : 0 < k) (g : ℝ) :
    (clusterRD (U := PairU T m) Prod.fst k hk).Var
      (simpleEst (clusterRD Prod.fst k hk) (pairθ T m g)) = 0 := by
  rw [var_simpleEst_clusterRD _ k hk hk0 (by simpa using hT)]
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast (by omega : T ≠ 0)
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hL : clusterInfl (clusterRD (U := PairU T m) Prod.fst k hk) (pairθ T m g) Prod.fst =
      fun _ => g := by
    funext τ
    unfold clusterInfl
    rw [sum_fstFiber τ (infl (clusterRD Prod.fst k hk) (pairθ T m g))]
    simp only [infl_clusterRD (U := PairU T m) Prod.fst k hk hk0, influence_pair]
    rw [Fintype.sum_prod_type]
    simp [nU]
    field_simp
    ring
  rw [hL]
  simp [popVar, nU]
  right
  field_simp
  ring

/-- **Complete randomization has positive variance.** In the pair example with [`m ≥ 1`
pairs](hyp:hm) in each of `T` clusters, treating `2mk` units, [`0 < k < T`](hyp:hk0,hkT), [the
variance of the simple estimator is `(1 − p)/(p(n − 1)) > 0`](goal) with `p = k/T` and
`n = 2mT`. -/
theorem var_pair_crd {T m : ℕ} (hm : 0 < m) (k : ℕ) (hk0 : 0 < k) (hkT : k < T)
    (hK : k * (m * 2) ≤ Fintype.card (PairU T m)) (g : ℝ) :
    (crd (k * (m * 2)) hK).Var (simpleEst (crd (k * (m * 2)) hK) (pairθ T m g)) =
        (1 - (k : ℝ) / T) / ((k : ℝ) / T * ((T : ℝ) * (m * 2) - 1)) ∧
      0 < (crd (k * (m * 2)) hK).Var (simpleEst (crd (k * (m * 2)) hK) (pairθ T m g)) := by
  have hK0 : 0 < k * (m * 2) := by positivity
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hkT' : (k : ℝ) < T := by exact_mod_cast hkT
  have hT' : (0 : ℝ) < T := by linarith
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have hn2 : 2 ≤ Fintype.card (PairU T m) := by rw [card_PairU]; nlinarith
  have hL : infl (crd (k * (m * 2)) hK) (pairθ T m g) =
      fun i => (if i.2.2 then 1 else -1) + g :=
    funext fun i => by rw [infl_crd _ hK hK0, influence_pair]
  have hv : popVar (infl (crd (k * (m * 2)) hK) (pairθ T m g)) = 1 := by
    rw [hL]
    have hm0 : (m : ℝ) ≠ 0 := by linarith
    simp only [popVar, nU, card_PairU, Fintype.sum_prod_type, Fintype.sum_bool]
    simp
    field_simp
    ring
  have hp : ((k * (m * 2) : ℕ) : ℝ) / (Fintype.card (PairU T m) : ℝ) = (k : ℝ) / T := by
    rw [card_PairU]
    have hm0 : (m : ℝ) ≠ 0 := by linarith
    push_cast
    field_simp
  have hn : nU (PairU T m) = (T : ℝ) * (m * 2) := by
    unfold nU; rw [card_PairU]; push_cast; ring
  have e := var_simpleEst_crd (k * (m * 2)) hK hK0 hn2 (pairθ T m g)
  rw [hv, hp, hn, mul_one] at e
  refine ⟨e, ?_⟩
  rw [e]
  have h1 : (k : ℝ) / T < 1 := (div_lt_one hT').mpr hkT'
  have h2 : (0 : ℝ) < (T : ℝ) * (m * 2) - 1 := by nlinarith
  exact div_pos (by linarith) (by positivity)

/-- The [cluster-randomized design](goal) at step [`s`](hyp:s) of the sequence: `s + 1` of the
`2(s + 1)` clusters treated, each cluster holding `s + 1` pairs. -/
noncomputable def pairClusterRD (s : ℕ) :
    FiniteDesign (PairU (2 * (s + 1)) (s + 1) → Bool) :=
  clusterRD Prod.fst (s + 1) (by simp)

/-- The [completely randomized design](goal) at step [`s`](hyp:s), treating the same number of
units, half of the population. -/
noncomputable def pairCRD (s : ℕ) : FiniteDesign (PairU (2 * (s + 1)) (s + 1) → Bool) :=
  crd ((s + 1) * ((s + 1) * 2)) (by rw [card_PairU]; exact Nat.mul_le_mul_right _ (by omega))

/-- **The §8.0.2 design comparison is false.** For [every `g`](hyp:g), along the sequence with
`T = 2(s + 1)` clusters of `s + 1` pairs: [`T/n → 0`; and at every `s`, effects are bounded by
`max 1 |g|`, there are no self-edges, every out-degree is at most one, the clusters have equal size,
both designs treat each unit with probability `1/2`, and the cluster-randomized variance is `0`
while the completely randomized one is positive](goal). -/
theorem clusterRD_larger_false (g : ℝ) :
    Tendsto (fun s : ℕ => ((2 * (s + 1) : ℕ) : ℝ) /
      (Fintype.card (PairU (2 * (s + 1)) (s + 1)) : ℝ)) atTop (𝓝 0) ∧
    ∀ s : ℕ,
      ((∀ i, |(pairθ (2 * (s + 1)) (s + 1) g).β i| ≤ max 1 |g|) ∧
        (∀ i j, |(pairθ (2 * (s + 1)) (s + 1) g).γ i j| ≤ max 1 |g|) ∧
        (∀ i, (pairθ (2 * (s + 1)) (s + 1) g).γ i i = 0) ∧
        (∀ i, outDeg (pairθ (2 * (s + 1)) (s + 1) g) i ≤ 1)) ∧
      (∀ τ : Fin (2 * (s + 1)),
        Fintype.card {i : PairU (2 * (s + 1)) (s + 1) // i.1 = τ} = (s + 1) * 2) ∧
      (∀ i, pr (pairClusterRD s) i = 1 / 2 ∧ pr (pairCRD s) i = 1 / 2) ∧
      (pairClusterRD s).Var
        (simpleEst (pairClusterRD s) (pairθ (2 * (s + 1)) (s + 1) g)) = 0 ∧
      0 < (pairCRD s).Var (simpleEst (pairCRD s) (pairθ (2 * (s + 1)) (s + 1) g)) := by
  constructor
  · have h : (fun s : ℕ => ((2 * (s + 1) : ℕ) : ℝ) /
        (Fintype.card (PairU (2 * (s + 1)) (s + 1)) : ℝ)) =
        fun s : ℕ => (1 / 2 : ℝ) * (1 / ((s : ℝ) + 1)) := by
      funext s
      have hs : (s : ℝ) + 1 ≠ 0 := by positivity
      rw [card_PairU]
      push_cast
      field_simp
    rw [h]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2 : ℝ)
  · intro s
    obtain ⟨h1, h2, h3, h4, -⟩ := pairθ_spec (2 * (s + 1)) (s + 1) g
    have hs : (s : ℝ) + 1 ≠ 0 := by positivity
    refine ⟨⟨h1, h2, h3, h4⟩, fun τ => by rw [card_fstFiber]; simp, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
    · unfold pairClusterRD
      rw [pr_clusterRD]
      simp only [Fintype.card_fin]
      push_cast
      field_simp
    · unfold pairCRD
      rw [pr_crd, card_PairU]
      push_cast
      field_simp
    · exact var_pair_clusterRD (by omega) (by omega) (s + 1) _ (by omega) g
    · exact (var_pair_crd (by omega) (s + 1) (by omega) (by omega) _ g).2

end YuAiroldiBorgsChayes
