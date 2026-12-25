/-
Yu, Airoldi, Borgs & Chayes (arXiv:2205.12803v2), §8.0.1 and §8.0.2: the bounds on the variance of
the influences, and why the printed ones are off by one.

The paper bounds `popVar L` by `B² d_max²` under complete randomization and `popVar L'` by
`B² (max_τ d̄_τ)²` under cluster randomization, where `d_max` is the maximum out-degree and `d̄_τ`
the average out-degree in cluster `τ`. Both forget the direct effect `β_i`, which adds one to the
out-degree. `Variance.lean` proves the corrected complete-randomization bound `B² (d_max + 1)²`.

* `outDeg`, `avgOutDeg`: the out-degree of a unit and the average out-degree in a cluster.
* `popVar_clusterInfl_le`, `var_simpleEst_clusterRD_le`: with clusters of equal size,
  `popVar L' ≤ B² (d + 1)²` whenever `d̄_τ ≤ d` for every cluster, and the variance bound it gives.
* `cliqueθ B d`: two groups of `d + 1` units, each a complete network, with every direct and edge
  effect `B` in one group and `−B` in the other. Every out-degree is `d`.
* `popVar_infl_crd_clique`, `popVar_clusterInfl_clique`: on this example both population variances
  equal `B² (d + 1)²`, for every `d`. So the printed bounds fail at every `d`, and the corrected
  ones are attained at every `d`.
-/
module

public import ExperimentLib.Papers.YuAiroldiBorgsChayes.Variance

@[expose] public section

open scoped BigOperators
open Finset Causalean.Experimentation.DesignBased

set_option linter.unusedSectionVars false

namespace YuAiroldiBorgsChayes

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The [out-degree](goal) of [unit `i`](hyp:i): the number of units `k` with `γ_{ik} ≠ 0`. -/
noncomputable def outDeg (θ : Params U) (i : U) : ℕ := (univ.filter fun k => θ.γ i k ≠ 0).card

omit [DecidableEq U] in
/-- If [`|β_i| ≤ B`](hyp:hβ) and [`|γ_{ik}| ≤ B`](hyp:hγ), then [`|β_i + Σ_k γ_{ik}|` is at most
`|B|` times one plus the out-degree of `i`](goal). -/
lemma abs_infl_le_outDeg (θ : Params U) {B : ℝ} (hβ : ∀ i, |θ.β i| ≤ B)
    (hγ : ∀ i k, |θ.γ i k| ≤ B) (i : U) :
    |θ.β i + ∑ k, θ.γ i k| ≤ |B| * ((outDeg θ i : ℝ) + 1) := by
  have hs : |∑ k, θ.γ i k| ≤ outDeg θ i * B := by
    rw [← Finset.sum_filter_ne_zero]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum fun k _ => hγ i k) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact le_rfl
  calc |θ.β i + ∑ k, θ.γ i k| ≤ |θ.β i| + |∑ k, θ.γ i k| := abs_add_le _ _
    _ ≤ B + outDeg θ i * B := add_le_add (hβ i) hs
    _ = B * ((outDeg θ i : ℝ) + 1) := by ring
    _ ≤ |B| * ((outDeg θ i : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)

section Cluster

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- The [average out-degree](goal) `d̄_τ` of the units in [cluster `τ`](hyp:τ). -/
noncomputable def avgOutDeg (θ : Params U) (π : U → C) (τ : C) : ℝ :=
  (∑ i : {i // π i = τ}, (outDeg θ i : ℝ)) / Fintype.card {i // π i = τ}

/-- Under cluster randomization with [at least one treated cluster](hyp:hk0), [the influence is
`L_i = β_i + Σ_k γ_{ik}`](goal). -/
theorem infl_clusterRD (π : U → C) (k : ℕ) (hk : k ≤ Fintype.card C) (hk0 : 0 < k)
    (θ : Params U) (i : U) : infl (clusterRD π k hk) θ i = θ.β i + ∑ j, θ.γ i j := by
  have hT : (0 : ℝ) < Fintype.card C := by exact_mod_cast lt_of_lt_of_le hk0 hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hp : (k : ℝ) / Fintype.card C ≠ 0 := by positivity
  unfold infl
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pr_clusterRD, pr_clusterRD]
  exact mul_div_cancel_left₀ _ hp

/-- **Corrected §8.0.2 bound.** For [clusters of equal size](hyp:hsize), [effects bounded by
`B`](hyp:hβ,hγ) and [average out-degree at most `d` in every cluster](hyp:hd),
[`popVar L' ≤ B² (d + 1)²`](goal). -/
theorem popVar_clusterInfl_le (π : U → C) (k : ℕ) (hk : k ≤ Fintype.card C) (hk0 : 0 < k)
    (hsize : ∀ τ, Fintype.card {i // π i = τ} * Fintype.card C = Fintype.card U)
    (θ : Params U) {B d : ℝ} (hβ : ∀ i, |θ.β i| ≤ B) (hγ : ∀ i k, |θ.γ i k| ≤ B)
    (hd : ∀ τ, avgOutDeg θ π τ ≤ d) :
    popVar (clusterInfl (clusterRD π k hk) θ π) ≤ B ^ 2 * (d + 1) ^ 2 := by
  rw [← sq_abs B, ← mul_pow]
  refine popVar_le_sq _ fun τ => ?_
  have hT : (0 : ℝ) < Fintype.card C := by exact_mod_cast lt_of_lt_of_le hk0 hk
  have hB0 : 0 ≤ |B| := abs_nonneg B
  have hd0 : 0 ≤ d := le_trans (by unfold avgOutDeg; positivity) (hd τ)
  have hn : (Fintype.card U : ℝ) =
      (Fintype.card {i // π i = τ} : ℝ) * (Fintype.card C : ℝ) := by
    exact_mod_cast (hsize τ).symm
  unfold clusterInfl nU
  rw [hn]
  rcases Nat.eq_zero_or_pos (Fintype.card {i // π i = τ}) with h0 | hpos
  · rw [h0]
    simp only [Nat.cast_zero, zero_mul, div_zero, abs_zero]
    positivity
  · have hm : (0 : ℝ) < Fintype.card {i // π i = τ} := by exact_mod_cast hpos
    have hs : |∑ i : {i // π i = τ}, infl (clusterRD π k hk) θ i| ≤
        |B| * (∑ i : {i // π i = τ}, (outDeg θ i : ℝ) + Fintype.card {i // π i = τ}) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ i : {i // π i = τ}, |B| * ((outDeg θ i : ℝ) + 1) :=
            Finset.sum_le_sum fun i _ => by
              rw [infl_clusterRD π k hk hk0]; exact abs_infl_le_outDeg θ hβ hγ i
        _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]; simp
    have ha := hd τ
    rw [avgOutDeg, div_le_iff₀ hm] at ha
    have e : (Fintype.card C : ℝ) /
        ((Fintype.card {i // π i = τ} : ℝ) * (Fintype.card C : ℝ)) =
          (Fintype.card {i // π i = τ} : ℝ)⁻¹ := by field_simp
    rw [e, abs_mul, abs_of_pos (inv_pos.mpr hm), inv_mul_le_iff₀ hm]
    calc _ ≤ _ := hs
      _ ≤ |B| * (d * Fintype.card {i // π i = τ} + Fintype.card {i // π i = τ}) :=
          mul_le_mul_of_nonneg_left (by linarith) hB0
      _ = _ := by ring

/-- **Corrected §8.0.2 variance bound.** Under cluster randomization of [`0 < k` of `T ≥ 2`
clusters](hyp:hk,hk0,hT) of [equal size](hyp:hsize), `p = k/T`, with [effects bounded by
`B`](hyp:hβ,hγ) and [average out-degrees at most `d`](hyp:hd),
[`Var ≤ (1 − p)/(p(T − 1)) · B² (d + 1)²`](goal). -/
theorem var_simpleEst_clusterRD_le (π : U → C) (k : ℕ) (hk : k ≤ Fintype.card C) (hk0 : 0 < k)
    (hT : 2 ≤ Fintype.card C)
    (hsize : ∀ τ, Fintype.card {i // π i = τ} * Fintype.card C = Fintype.card U)
    (θ : Params U) {B d : ℝ} (hβ : ∀ i, |θ.β i| ≤ B) (hγ : ∀ i k, |θ.γ i k| ≤ B)
    (hd : ∀ τ, avgOutDeg θ π τ ≤ d) :
    (clusterRD π k hk).Var (simpleEst (clusterRD π k hk) θ) ≤
      (1 - (k : ℝ) / Fintype.card C) / ((k : ℝ) / Fintype.card C * (nU C - 1)) *
        (B ^ 2 * (d + 1) ^ 2) := by
  rw [var_simpleEst_clusterRD π k hk hk0 hT θ]
  have hT' : (2 : ℝ) ≤ Fintype.card C := by exact_mod_cast hT
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hkT : (k : ℝ) ≤ Fintype.card C := by exact_mod_cast hk
  have h1 : (k : ℝ) / Fintype.card C ≤ 1 := (div_le_one (by linarith)).mpr hkT
  have h2 : 0 < (k : ℝ) / Fintype.card C * (nU C - 1) := by
    have : (0 : ℝ) < nU C - 1 := by unfold nU; linarith
    have : (0 : ℝ) < Fintype.card C := by linarith
    positivity
  exact mul_le_mul_of_nonneg_left (popVar_clusterInfl_le π k hk hk0 hsize θ hβ hγ hd)
    (div_nonneg (by linarith) h2.le)

end Cluster

/-! ### Sums over the fibers of a product -/

/-- The [fiber of the first projection](goal) over [`a`](hyp:a) is the second factor. -/
def fstFiber {A V : Type*} (a : A) : {i : A × V // i.1 = a} ≃ V where
  toFun i := i.1.2
  invFun b := ⟨(a, b), rfl⟩
  left_inv := by rintro ⟨⟨_, b⟩, rfl⟩; rfl
  right_inv _ := rfl

lemma card_fstFiber {A V : Type*} [Fintype A] [DecidableEq A] [Fintype V] (a : A) :
    Fintype.card {i : A × V // i.1 = a} = Fintype.card V :=
  Fintype.card_congr (fstFiber a)

lemma sum_fstFiber {A V : Type*} [Fintype A] [DecidableEq A] [Fintype V] (a : A)
    (f : A × V → ℝ) : ∑ i : {i : A × V // i.1 = a}, f i = ∑ b, f (a, b) :=
  Fintype.sum_equiv (fstFiber a) _ _ (by rintro ⟨⟨_, b⟩, rfl⟩; rfl)

/-! ### The example -/

/-- [`B` for `true` and `−B` for `false`](goal). -/
def sgnB (B : ℝ) (t : Bool) : ℝ := if t then B else -B

lemma abs_sgnB {B : ℝ} (hB : 0 < B) (t : Bool) : |sgnB B t| = B := by
  cases t <;> simp [sgnB, abs_of_pos hB]

lemma sgnB_ne {B : ℝ} (hB : 0 < B) (t : Bool) : sgnB B t ≠ 0 := by
  cases t <;> simp [sgnB, hB.ne']

/-- The [two-clique example](goal): two groups of `d + 1` units, no baselines, every direct effect
and every effect between distinct units of a group equal to `B` in one group and `−B` in the
other. -/
def cliqueθ (B : ℝ) (d : ℕ) : Params (Bool × Fin (d + 1)) where
  α := fun _ => 0
  β := fun i => sgnB B i.1
  γ := fun i j => if i.1 = j.1 ∧ i.2 ≠ j.2 then sgnB B i.1 else 0

lemma card_clique (d : ℕ) (i : Bool × Fin (d + 1)) :
    (univ.filter fun j : Bool × Fin (d + 1) => i.1 = j.1 ∧ i.2 ≠ j.2).card = d := by
  have h : (univ.filter fun j : Bool × Fin (d + 1) => i.1 = j.1 ∧ i.2 ≠ j.2) =
      {i.1} ×ˢ univ.erase i.2 := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, mem_erase, and_true]
    exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
  rw [h, card_product, card_singleton, card_erase_of_mem (mem_univ _)]
  simp

lemma outDeg_clique {B : ℝ} (hB : 0 < B) (d : ℕ) (i : Bool × Fin (d + 1)) :
    outDeg (cliqueθ B d) i = d := by
  unfold outDeg
  refine Eq.trans ?_ (card_clique d i)
  congr 1
  ext j
  simp [cliqueθ, sgnB_ne hB]

lemma influence_clique (B : ℝ) (d : ℕ) (i : Bool × Fin (d + 1)) :
    (cliqueθ B d).β i + ∑ j, (cliqueθ B d).γ i j = sgnB B i.1 * (d + 1) := by
  simp only [cliqueθ]
  rw [← Finset.sum_filter, Finset.sum_const, card_clique, nsmul_eq_mul]
  ring

/-- The [properties of the example](goal): for [`B > 0`](hyp:hB), effects bounded by `B`, no
self-edges, and every out-degree equal to `d`. -/
theorem cliqueθ_spec {B : ℝ} (hB : 0 < B) (d : ℕ) :
    (∀ i, |(cliqueθ B d).β i| ≤ B) ∧ (∀ i k, |(cliqueθ B d).γ i k| ≤ B) ∧
      (∀ i, (cliqueθ B d).γ i i = 0) ∧ ∀ i, outDeg (cliqueθ B d) i = d := by
  refine ⟨fun i => (abs_sgnB hB _).le, fun i k => ?_, fun i => by simp [cliqueθ],
    outDeg_clique hB d⟩
  simp only [cliqueθ]
  split_ifs
  · exact (abs_sgnB hB _).le
  · simp [hB.le]

/-- **The §8.0.1 bound fails at every out-degree.** For [`B > 0`](hyp:hB) and [any `d`](hyp:d), the
two-clique example has effects bounded by `B`, no self-edges and every out-degree equal to `d`, and
[under complete randomization `popVar L = B² (d + 1)² > B² d²`](goal). -/
theorem popVar_infl_crd_clique {B : ℝ} (hB : 0 < B) (d : ℕ) :
    ((∀ i, |(cliqueθ B d).β i| ≤ B) ∧ (∀ i k, |(cliqueθ B d).γ i k| ≤ B) ∧
      (∀ i, (cliqueθ B d).γ i i = 0) ∧ ∀ i, outDeg (cliqueθ B d) i = d) ∧
    ∀ (k : ℕ) (hk : k ≤ Fintype.card (Bool × Fin (d + 1))), 0 < k →
      popVar (infl (crd k hk) (cliqueθ B d)) = B ^ 2 * ((d : ℝ) + 1) ^ 2 ∧
      B ^ 2 * (d : ℝ) ^ 2 < popVar (infl (crd k hk) (cliqueθ B d)) := by
  refine ⟨cliqueθ_spec hB d, fun k hk hk0 => ?_⟩
  have hL : infl (crd k hk) (cliqueθ B d) = fun i => sgnB B i.1 * ((d : ℝ) + 1) :=
    funext fun i => by rw [infl_crd k hk hk0, influence_clique]
  have hv : popVar (infl (crd k hk) (cliqueθ B d)) = B ^ 2 * ((d : ℝ) + 1) ^ 2 := by
    rw [hL]
    have h1 : (d : ℝ) + 1 ≠ 0 := by positivity
    simp [popVar, nU, Fintype.sum_prod_type, sgnB]
    field_simp
  refine ⟨hv, ?_⟩
  rw [hv]
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hB2 : 0 < B ^ 2 := by positivity
  nlinarith

/-- **The §8.0.2 bound fails at every average out-degree.** For [`B > 0`](hyp:hB) and [any
`d`](hyp:d), take the two groups of the two-clique example as clusters. They have equal size and
average out-degree `d`, and [under cluster randomization `popVar L' = B² (d + 1)² > B² d²`](goal).
-/
theorem popVar_clusterInfl_clique {B : ℝ} (hB : 0 < B) (d : ℕ) :
    ((∀ i, |(cliqueθ B d).β i| ≤ B) ∧ (∀ i k, |(cliqueθ B d).γ i k| ≤ B) ∧
      (∀ i, (cliqueθ B d).γ i i = 0) ∧
      (∀ τ : Bool, Fintype.card {i : Bool × Fin (d + 1) // i.1 = τ} * Fintype.card Bool =
        Fintype.card (Bool × Fin (d + 1))) ∧
      ∀ τ, avgOutDeg (cliqueθ B d) Prod.fst τ = d) ∧
    ∀ (k : ℕ) (hk : k ≤ Fintype.card Bool), 0 < k →
      popVar (clusterInfl (clusterRD Prod.fst k hk) (cliqueθ B d) Prod.fst) =
        B ^ 2 * ((d : ℝ) + 1) ^ 2 ∧
      B ^ 2 * (d : ℝ) ^ 2 <
        popVar (clusterInfl (clusterRD Prod.fst k hk) (cliqueθ B d) Prod.fst) := by
  have h1 : (d : ℝ) + 1 ≠ 0 := by positivity
  obtain ⟨s1, s2, s3, s4⟩ := cliqueθ_spec hB d
  refine ⟨⟨s1, s2, s3, fun τ => ?_, fun τ => ?_⟩, fun k hk hk0 => ?_⟩
  · rw [card_fstFiber]; simp [mul_comm]
  · unfold avgOutDeg
    simp only [s4]
    rw [Finset.sum_const, Finset.card_univ, card_fstFiber]
    simp
    field_simp
  have hL : clusterInfl (clusterRD Prod.fst k hk) (cliqueθ B d) Prod.fst =
      fun τ => sgnB B τ * ((d : ℝ) + 1) := by
    funext τ
    unfold clusterInfl
    rw [sum_fstFiber τ (infl (clusterRD Prod.fst k hk) (cliqueθ B d))]
    simp only [infl_clusterRD (U := Bool × Fin (d + 1)) Prod.fst k hk hk0, influence_clique]
    simp [nU]
    field_simp
  have hv : popVar (clusterInfl (clusterRD Prod.fst k hk) (cliqueθ B d) Prod.fst) =
      B ^ 2 * ((d : ℝ) + 1) ^ 2 := by
    rw [hL]
    simp [popVar, nU, sgnB]
    ring
  refine ⟨hv, ?_⟩
  rw [hv]
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hB2 : 0 < B ^ 2 := by positivity
  nlinarith

end YuAiroldiBorgsChayes
