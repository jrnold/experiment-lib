module

public import ExperimentLib.Papers.YuZhaoLiu.Exclusion

/-!
# Sample splitting (Definitions 1 and 2, Sections 3.2 and 4.1)

Yu, Zhao, and Liu (2026), Sections 3.2 and 4.1.

## Main results

* `cluster_nonoverlap`, `cluster_assumption2`, `cluster_unbiased`: under partial interference,
  cluster-level splitting on the interference clusters needs no neighborhood exclusion.
* `mem_necfTrain_dir_iff`, `mem_necfTrain_ind_iff`: who is retained by Algorithm 1.
* `unitSplit_Pr_avoid`: under unit-level splitting a set of `m` units avoids fold `k` with
  probability `(1 − 1/K)^m`.
* `retention_dir`, `retention_ind`: the retention probabilities `(1 − 1/K)^{n_i+1}` and
  `(1 − 1/K)^{ñ_i+1}` of Section 4.1 (exact).
* `E_excluded_fraction_dir`, `excluded_fraction_le`: the expected excluded fraction, and the
  Section 3.2 bound `C/(C+1)` for `K ≥ (C+1)(1+nρ_n)` when `C ≥ 1`.
* `excluded_fraction_counterexample`: the bound fails for `C = 1/2`.
-/

@[expose] public section

open scoped BigOperators
open Finset Causalean.Experimentation.DesignBased ExperimentLib.Statistics.DesignBased

namespace ExperimentLib.YuZhaoLiu

variable {U : Type*} [Fintype U] [DecidableEq U] (g : InNbhd U) {K : ℕ}

omit [Fintype U] in
/-- [`O_{*,i} ⊆ M_i`](goal). -/
theorem wSet_subset (est : Estimand) (i : U) : wSet g est i ⊆ assignNbhd g i := by
  cases est with
  | dir => simp [wSet, assignNbhd]
  | ind => exact subset_insert i (g.N i)
  | gate => exact Subset.rfl

/-! ### Cluster-level splitting under partial interference -/

section Cluster

variable {C : Type*} [Fintype C] [DecidableEq C] (c : U → C)

omit [Fintype C] [DecidableEq C] in
/-- **Section 3.2.** Under [partial interference](hyp:hPI) (every in-neighbor of a unit is in
its cluster), [standard cross-fitting `T_k = I_kᶜ` satisfies non-overlap](goal) for every split
that is [constant on the clusters](hyp:σ). -/
theorem cluster_nonoverlap (hPI : ∀ i, ∀ j ∈ g.N i, c j = c i) (σ : C → Fin K)
    (est : Estimand) (k : Fin K) :
    Disjoint (nbhdUnion g (univ \ fold (fun i => σ (c i)) k))
      (foldSet g est (fun i => σ (c i)) k) := by
  have hM : ∀ i, ∀ l ∈ assignNbhd g i, c l = c i := fun i l hl => by
    rcases mem_insert.mp hl with rfl | hl
    · rfl
    · exact hPI i l hl
  rw [disjoint_left]
  intro l hl hl'
  obtain ⟨j, hj, hlj⟩ := mem_biUnion.mp hl
  obtain ⟨i, hi, hli⟩ := mem_biUnion.mp hl'
  have hjk : σ (c j) ≠ k := by simpa [fold] using hj
  have hik : σ (c i) = k := by simpa [fold] using hi
  rw [← hM j l hlj, hM i l (wSet_subset g est i hli)] at hjk
  exact hjk hik

/-- [Every split of positive probability under cluster-level splitting is constant on the
clusters](goal). -/
theorem clusterSplit_support [NeZero K] {s : U → Fin K} (hs : (clusterSplit c K).p s ≠ 0) :
    ∃ σ : C → Fin K, s = fun i => σ (c i) := by
  classical
  by_contra h
  push Not at h
  apply hs
  unfold clusterSplit
  rw [FiniteDesign.map_p]
  refine sum_eq_zero fun σ _ => ?_
  simp [Ne.symm (h σ)]

/-- **Section 3.2.** Under [partial interference](hyp:hPI), [Bernoulli randomization](hyp:r) and
[cluster-level splitting on the interference clusters](hyp:c), [standard cross-fitting satisfies
Assumption 2](goal): no neighborhood exclusion is required. -/
theorem cluster_assumption2 [NeZero K] (hPI : ∀ i, ∀ j ∈ g.N i, c j = c i) (r : ℝ) (hr0 : 0 < r)
    (hr1 : r < 1) (est : Estimand) :
    Assumption2 g (bernUniform U r hr0.le hr1.le) (clusterSplit c K)
      (fun s k => univ \ fold s k) est := by
  refine assumption2_of_nonoverlap g r hr0 hr1 _ _ est fun s hs k => ?_
  obtain ⟨σ, rfl⟩ := clusterSplit_support c hs
  exact cluster_nonoverlap g c hPI σ est k

/-- **Section 3.2.** Under [Assumption 1](hyp:hNIA), [partial interference](hyp:hPI),
[Bernoulli randomization](hyp:r) and [cluster-level splitting](hyp:c), standard cross-fitting
with [any fitting rule using only the training data](hyp:hfit) is
[unbiased](goal). -/
theorem cluster_unbiased [NeZero K] {X : Type*} (hPI : ∀ i, ∀ j ∈ g.N i, c j = c i) (r : ℝ)
    (hr0 : 0 < r) (hr1 : r < 1) (fhat : (U → Fin K) → Fin K → (U → Bool) → X → ℝ)
    (y : U → (U → Bool) → ℝ) (x : U → X) (est : Estimand) (hNIA : NIA g y)
    (hfit : UsesTrainingData g y (fun s k => univ \ fold s k) fhat) :
    jointE (clusterSplit c K) (bernUniform U r hr0.le hr1.le)
        (adjEst g (bernUniform U r hr0.le hr1.le) y x fhat est)
      = tau g (bernUniform U r hr0.le hr1.le) y est :=
  adjEst_unbiased g _ _ _ fhat y x est hNIA (cluster_assumption2 g c hPI r hr0 hr1 est) hfit

end Cluster

/-! ### Retention under unit-level splitting -/

omit [Fintype U] in
/-- [`j` is in a second-order neighborhood of `i` iff `i` is in one of `j`'s](goal). -/
theorem mem_secondNbhd_comm [Fintype U] (i j : U) : j ∈ secondNbhd g i ↔ i ∈ secondNbhd g j := by
  simp only [secondNbhd, mem_filter, mem_univ, true_and, ne_comm, disjoint_comm]

/-- [Algorithm 1 keeps `j` for the direct effect iff no unit of `M_j` is in fold `k`](goal). -/
theorem mem_necfTrain_dir_iff (s : U → Fin K) (k : Fin K) (j : U) :
    j ∈ necfTrain g .dir s k ↔ ∀ l ∈ assignNbhd g j, s l ≠ k := by
  simp only [necfTrain, exclSet, mem_sdiff, mem_univ, true_and, mem_biUnion, fold, mem_filter,
    mem_insert, outNbhd, assignNbhd, not_exists, not_and]
  constructor
  · rintro h l (rfl | hl) hlk
    · exact h l hlk (Or.inl rfl)
    · exact h l hlk (Or.inr hl)
  · rintro h l hlk (rfl | hl)
    · exact h _ (Or.inl rfl) hlk
    · exact h l (Or.inr hl) hlk

/-- [Algorithm 1 keeps `j` for the indirect effect and GATE iff no unit of `{j} ∪ Ñ_j` is in
fold `k`](goal). -/
theorem mem_necfTrain_ind_iff (s : U → Fin K) (k : Fin K) (j : U) :
    j ∈ necfTrain g .ind s k ↔ ∀ l ∈ insert j (secondNbhd g j), s l ≠ k := by
  simp only [necfTrain, exclSet, mem_sdiff, mem_univ, true_and, mem_biUnion, fold, mem_filter,
    mem_insert, not_exists, not_and]
  constructor
  · rintro h l (rfl | hl) hlk
    · exact h l hlk (Or.inl rfl)
    · exact h l hlk (Or.inr ((mem_secondNbhd_comm g l _).mpr hl))
  · rintro h l hlk (rfl | hl)
    · exact h _ (Or.inl rfl) hlk
    · exact h l (Or.inr ((mem_secondNbhd_comm g l j).mp hl)) hlk

/-- Under [unit-level splitting](hyp:K), [a set of units avoids fold `k` with probability
`(1 − 1/K)^{|S|}`](goal). -/
theorem unitSplit_Pr_avoid [NeZero K] (S : Finset U) (k : Fin K) :
    (unitSplit U K).Pr (fun s => ∀ l ∈ S, s l ≠ k) = (1 - 1 / (K : ℝ)) ^ S.card := by
  have hind : ∀ s : U → Fin K, FiniteDesign.ind (fun s : U → Fin K => ∀ l ∈ S, s l ≠ k) s
      = ∏ l, (fun l (a : Fin K) => if l ∈ S then (if a = k then (0 : ℝ) else 1) else 1)
          l (s l) := by
    intro s
    unfold FiniteDesign.ind
    split_ifs with h
    · refine (prod_eq_one fun l _ => ?_).symm
      dsimp only
      split_ifs with hl hk
      · exact absurd hk (h l hl)
      · rfl
      · rfl
    · push Not at h
      obtain ⟨l, hl, hk⟩ := h
      exact (prod_eq_zero (mem_univ l) (by simp [hl, hk])).symm
  unfold FiniteDesign.Pr unitSplit
  rw [FiniteDesign.E_congr _ hind]
  rw [FiniteDesign.E_prod_prod (fun _ : U => uniformDesign (Fin K))
    (fun l (a : Fin K) => if l ∈ S then (if a = k then (0 : ℝ) else 1) else 1)]
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hE : ∀ l, (uniformDesign (Fin K)).E
      (fun a => if l ∈ S then (if a = k then (0 : ℝ) else 1) else 1)
      = if l ∈ S then 1 - 1 / (K : ℝ) else 1 := by
    intro l
    rw [E_uniformDesign]
    split_ifs with hl
    · have : ∑ a : Fin K, (if a = k then (0 : ℝ) else 1) = (K : ℝ) - 1 := by
        rw [Finset.sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_one,
          filter_ne' univ k, card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin,
          Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne K)), Nat.cast_one]
      rw [this, Fintype.card_fin]
      field_simp
    · simp [Fintype.card_fin, hK]
  simp only [hE]
  rw [prod_ite_mem, univ_inter, prod_const]

/-- **Section 4.1, direct effect.** Under [unit-level splitting](hyp:K), unit `j` is retained
in Algorithm 1's direct-effect training set for fold `k` with [probability
`(1 − 1/K)^{n_j + 1}`](goal). -/
theorem retention_dir [NeZero K] (k : Fin K) (j : U) :
    (unitSplit U K).Pr (fun s => j ∈ necfTrain g .dir s k)
      = (1 - 1 / (K : ℝ)) ^ ((g.N j).card + 1) := by
  have h : (unitSplit U K).Pr (fun s => j ∈ necfTrain g .dir s k)
      = (unitSplit U K).Pr (fun s => ∀ l ∈ assignNbhd g j, s l ≠ k) :=
    FiniteDesign.E_congr _ fun s => by
      simp only [FiniteDesign.ind, mem_necfTrain_dir_iff]
  rw [h, unitSplit_Pr_avoid, assignNbhd, card_insert_of_notMem (g.irrefl j)]

/-- **Section 4.1, indirect effect.** Under [unit-level splitting](hyp:K), unit `j` is retained
in Algorithm 1's indirect-effect training set for fold `k` with [probability
`(1 − 1/K)^{ñ_j + 1}`](goal), exactly, where `ñ_j = |Ñ_j|`. -/
theorem retention_ind [NeZero K] (k : Fin K) (j : U) :
    (unitSplit U K).Pr (fun s => j ∈ necfTrain g .ind s k)
      = (1 - 1 / (K : ℝ)) ^ ((secondNbhd g j).card + 1) := by
  have h : (unitSplit U K).Pr (fun s => j ∈ necfTrain g .ind s k)
      = (unitSplit U K).Pr (fun s => ∀ l ∈ insert j (secondNbhd g j), s l ≠ k) :=
    FiniteDesign.E_congr _ fun s => by
      simp only [FiniteDesign.ind, mem_necfTrain_ind_iff]
  have hj : j ∉ secondNbhd g j := by simp [secondNbhd]
  rw [h, unitSplit_Pr_avoid, card_insert_of_notMem hj]

/-! ### The choice of `K` (Section 3.2) -/

/-- [The expected fraction of units excluded from the direct-effect training set for fold `k`
is `n⁻¹ ∑_j {1 − (1 − 1/K)^{n_j+1}}`](goal) under [unit-level splitting](hyp:K). -/
theorem E_excluded_fraction_dir [NeZero K] (k : Fin K) :
    (unitSplit U K).E (fun s => ((exclSet g .dir s k).card : ℝ) / Fintype.card U)
      = (Fintype.card U : ℝ)⁻¹ * ∑ j, (1 - (1 - 1 / (K : ℝ)) ^ ((g.N j).card + 1)) := by
  have hcard : ∀ s : U → Fin K, ((exclSet g .dir s k).card : ℝ) / Fintype.card U
      = (Fintype.card U : ℝ)⁻¹ * ∑ j, (1 - FiniteDesign.ind
          (fun s : U → Fin K => j ∈ necfTrain g .dir s k) s) := by
    intro s
    rw [div_eq_inv_mul]
    congr 1
    have : ∀ j, (1 : ℝ) - FiniteDesign.ind (fun s : U → Fin K => j ∈ necfTrain g .dir s k) s
        = if j ∈ exclSet g .dir s k then 1 else 0 := by
      intro j
      simp only [FiniteDesign.ind, necfTrain, mem_sdiff, mem_univ, true_and]
      split_ifs <;> simp_all
    simp only [this]
    rw [sum_boole, filter_mem_eq_inter, univ_inter]
  rw [FiniteDesign.E_congr _ hcard, FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [FiniteDesign.E_sub, FiniteDesign.E_const]
  exact congrArg _ (retention_dir g k j)

/-- **Section 3.2, the choice of `K`, as it holds.** Under [unit-level splitting](hyp:K), if
[every in-degree is at most `C d`](hyp:hdeg) (Assumption 3(iv), with `d = nρ_n`) and
[`K ≥ (C+1)(1+d)`](hyp:hK), then [the expected fraction of units excluded from each
direct-effect training set is at most `C/(C+1)`](goal), provided [`C ≥ 1`](hyp:hC). The
paper's `K = max{2, ⌈(C+1)(1+nρ_n)⌉}` satisfies `hK`. -/
theorem excluded_fraction_le [NeZero K] (C d : ℝ) (hC : 1 ≤ C) (hd : 0 ≤ d)
    (hdeg : ∀ j, ((g.N j).card : ℝ) ≤ C * d) (hK : (C + 1) * (1 + d) ≤ K) (k : Fin K) :
    (unitSplit U K).E (fun s => ((exclSet g .dir s k).card : ℝ) / Fintype.card U)
      ≤ C / (C + 1) := by
  rw [E_excluded_fraction_dir]
  have hKpos : (0 : ℝ) < K := by nlinarith
  have hterm : ∀ j, 1 - (1 - 1 / (K : ℝ)) ^ ((g.N j).card + 1) ≤ C / (C + 1) := by
    intro j
    have hb := one_add_mul_le_pow (a := -(1 / (K : ℝ)))
      (by have : 1 / (K : ℝ) ≤ 1 := by
            rw [div_le_one hKpos]; nlinarith
          linarith) ((g.N j).card + 1)
    have h1 : 1 - (1 - 1 / (K : ℝ)) ^ ((g.N j).card + 1)
        ≤ (((g.N j).card : ℝ) + 1) / K := by
      rw [← sub_eq_add_neg] at hb
      push_cast at hb
      rw [add_div, div_eq_mul_one_div ((g.N j).card : ℝ)]
      linarith
    refine h1.trans ?_
    rw [div_le_div_iff₀ hKpos (by linarith)]
    have := hdeg j
    nlinarith
  rcases Nat.eq_zero_or_pos (Fintype.card U) with hn | hn
  · rw [hn]; simp only [Nat.cast_zero, inv_zero, zero_mul]; positivity
  · have hn' : (0 : ℝ) < Fintype.card U := by exact_mod_cast hn
    rw [inv_mul_le_iff₀ hn']
    calc ∑ j, (1 - (1 - 1 / (K : ℝ)) ^ ((g.N j).card + 1))
        ≤ ∑ _j : U, C / (C + 1) := sum_le_sum fun j _ => hterm j
      _ = Fintype.card U * (C / (C + 1)) := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- The [average in-degree](goal) `nρ_n = m/n = n⁻¹ ∑ⱼ |N_j|` of the network. -/
noncomputable def avgInDeg : ℝ := (Fintype.card U : ℝ)⁻¹ * ∑ j, ((g.N j).card : ℝ)

/-- **Assumption 3(iv) forces `C ≥ 1` once there is an edge.** If [some unit has an
in-neighbor](hyp:hedge) and [every in-degree is at most `C nρ_n`](hyp:hdeg), with `nρ_n` the
average in-degree, then [`C ≥ 1`](goal): the maximum in-degree is at least the average. -/
theorem one_le_of_inDeg_le_avg (C : ℝ) (hedge : ∃ j, (g.N j).Nonempty)
    (hdeg : ∀ j, ((g.N j).card : ℝ) ≤ C * avgInDeg g) : 1 ≤ C := by
  obtain ⟨j0, hj0⟩ := hedge
  have hn : (0 : ℝ) < Fintype.card U := by
    have : Nonempty U := ⟨j0⟩
    exact_mod_cast Fintype.card_pos
  have hS : (0 : ℝ) < ∑ j, ((g.N j).card : ℝ) :=
    lt_of_lt_of_le (by exact_mod_cast hj0.card_pos)
      (single_le_sum (f := fun j => ((g.N j).card : ℝ)) (fun _ _ => by positivity) (mem_univ j0))
  have hsum : ∑ j, ((g.N j).card : ℝ) ≤ ∑ _j : U, C * avgInDeg g := sum_le_sum fun j _ => hdeg j
  rw [sum_const, card_univ, nsmul_eq_mul, avgInDeg, ← mul_assoc, mul_comm _ C, mul_assoc,
    ← mul_assoc (Fintype.card U : ℝ), mul_inv_cancel₀ hn.ne', one_mul] at hsum
  nlinarith

/-- **Section 3.2, the choice of `K`, in the paper's setting.** Under [unit-level
splitting](hyp:K), if [the network has an edge](hyp:hedge), [every in-degree is at most
`C nρ_n`](hyp:hdeg) with `nρ_n` the average in-degree (Assumption 3(iv)), and
[`K ≥ (C+1)(1+nρ_n)`](hyp:hK), then [the expected fraction of units excluded from each
direct-effect training set is at most `C/(C+1)`](goal). No condition on `C` is needed:
`one_le_of_inDeg_le_avg` supplies `C ≥ 1`. -/
theorem excluded_fraction_le_of_edge [NeZero K] (C : ℝ) (hedge : ∃ j, (g.N j).Nonempty)
    (hdeg : ∀ j, ((g.N j).card : ℝ) ≤ C * avgInDeg g)
    (hK : (C + 1) * (1 + avgInDeg g) ≤ K) (k : Fin K) :
    (unitSplit U K).E (fun s => ((exclSet g .dir s k).card : ℝ) / Fintype.card U)
      ≤ C / (C + 1) :=
  excluded_fraction_le g C (avgInDeg g) (one_le_of_inDeg_le_avg g C hedge hdeg)
    (by unfold avgInDeg; positivity) hdeg hK k

/-- **Section 3.2, the choice of `K`, counterexample.** For every number of units `n + 1`, the
edgeless graph (`nρ_n = 0`, so Assumption 3(iv) holds with `C = 1/2`) and
`K = max{2, ⌈(C+1)(1+nρ_n)⌉} = 2` give [an expected excluded fraction `1/2 > C/(C+1) = 1/3`](goal).
The printed bound fails only for edgeless graphs with `C < 1`. -/
theorem excluded_fraction_counterexample (n : ℕ) :
    (2 : ℤ) = max 2 ⌈((1 / 2 : ℝ) + 1) * (1 + 0)⌉
      ∧ avgInDeg (InNbhd.empty : InNbhd (Fin (n + 1))) = 0
      ∧ (∀ j : Fin (n + 1), (((InNbhd.empty : InNbhd (Fin (n + 1))).N j).card : ℝ) ≤ (1 / 2) * 0)
      ∧ (unitSplit (Fin (n + 1)) 2).E
          (fun s => ((exclSet (InNbhd.empty : InNbhd (Fin (n + 1))) .dir s 0).card : ℝ)
            / Fintype.card (Fin (n + 1))) = 1 / 2
      ∧ (1 / 2 : ℝ) / (1 / 2 + 1) < 1 / 2 := by
  refine ⟨?_, by simp [avgInDeg, InNbhd.empty], fun j => by simp [InNbhd.empty], ?_, by norm_num⟩
  · have : ⌈((1 / 2 : ℝ) + 1) * (1 + 0)⌉ = 2 := by
      rw [Int.ceil_eq_iff]; norm_num
    rw [this]; rfl
  · rw [E_excluded_fraction_dir]
    simp [InNbhd.empty]
    field_simp

end ExperimentLib.YuZhaoLiu
