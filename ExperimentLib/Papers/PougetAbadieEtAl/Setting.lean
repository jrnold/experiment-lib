module

public import ExperimentLib.Statistics.DesignBased.ClusterSample

/-!
# The hierarchical design of Pouget-Abadie et al. (2019)

The two-level design of Pouget-Abadie, Saveski, Saint-Jacques, Duan, Xu, Ghosh, and Airoldi
(arXiv:1704.01190v4, Section 2.2). The units are `C × Fin k`: `M = |C|` clusters of `k` units
each (the paper's balanced clustering). The design draws

1. `ω`, a uniform `m₁`-subset of the clusters, the completely randomized (cr) arm; the other
   `m₂ = M - m₁` clusters form the cluster-randomized (cbr) arm;
2. given `ω`, a uniform `n₁t`-subset `A` of the `n₁ = m₁k` cr-arm units, the treated units there;
3. given `ω`, independently, a uniform `m₂t`-subset `B` of the cbr-arm clusters, the treated
   clusters there.

Every triple is equally likely, so expectations are nested uniform averages (`hierE`).

## Main definitions

* `crUnits ω`, `cbrClusters ω`: the two arms.
* `hierE`, `hierVar`: expectation and variance under the hierarchical design.
* `tauCr`, `tauCbr`, `delta`: the paper's `τ̂_cr`, `τ̂_cbr` and `Δ = τ̂_cr - τ̂_cbr`, under no
  interference (outcomes are fixed potential outcomes `y1`, `y0`).
* `Sizes`: the arm sizes are nondegenerate.

## Main results

* `hierE_delta`: under no interference `E(Δ) = 0` (Theorem 1, first display).
* `hierVar_eq_total`: the law of total variance for the design.

## References

* [pougetabadie2019]
-/

@[expose] public section

open scoped BigOperators
open Finset ExperimentLib.Statistics.DesignBased

namespace ExperimentLib.PougetAbadieEtAl

variable {C : Type*} [Fintype C] [DecidableEq C] {k : ℕ}

/-- The [units of the completely randomized arm](goal): all units of the clusters in `ω`. -/
def crUnits (k : ℕ) (ω : Finset C) : Finset (C × Fin k) := ω ×ˢ univ

/-- The [clusters of the cluster-randomized arm](goal): those not in `ω`. -/
def cbrClusters (ω : Finset C) : Finset C := univ \ ω

/-- **The hierarchical design.** [The expectation of `F ω A B`](goal) when `ω` is a uniform
`m₁`-subset of the clusters (the cr arm), `A` a uniform `n₁t`-subset of the cr arm's units and
`B` an independent uniform `m₂t`-subset of the cbr arm's clusters. -/
noncomputable def hierE (k m1 n1t m2t : ℕ) (F : Finset C → Finset (C × Fin k) → Finset C → ℝ) :
    ℝ :=
  subsetAvg univ m1 fun ω => subsetAvg (crUnits k ω) n1t fun A =>
    subsetAvg (cbrClusters ω) m2t fun B => F ω A B

/-- The [variance under the hierarchical design](goal). -/
noncomputable def hierVar (k m1 n1t m2t : ℕ)
    (F : Finset C → Finset (C × Fin k) → Finset C → ℝ) : ℝ :=
  hierE k m1 n1t m2t fun ω A B => (F ω A B - hierE k m1 n1t m2t F) ^ 2

/-- The paper's [`τ̂_cr`, the difference in means over the cr arm](goal), with treated set
`A`, under no interference: `y1`, `y0` are the potential outcomes. -/
noncomputable def tauCr (n1t : ℕ) (y1 y0 : C × Fin k → ℝ) (ω : Finset C)
    (A : Finset (C × Fin k)) : ℝ :=
  dimOn (crUnits k ω) n1t y1 y0 A

/-- The paper's [`τ̂_cbr = (m_cbr/n_cbr)(Ȳ⁺_{cbr,t} - Ȳ⁺_{cbr,c})`](goal), the
Horvitz–Thompson estimator over the cbr arm with treated clusters `B`; with clusters of size
`k`, `m_cbr/n_cbr = 1/k`. -/
noncomputable def tauCbr (m2t : ℕ) (y1 y0 : C × Fin k → ℝ) (ω : Finset C) (B : Finset C) : ℝ :=
  (k : ℝ)⁻¹ * dimOn (cbrClusters ω) m2t (clusterTotal y1) (clusterTotal y0) B

/-- The [test statistic `Δ = τ̂_cr - τ̂_cbr`](goal). -/
noncomputable def delta (n1t m2t : ℕ) (y1 y0 : C × Fin k → ℝ) (ω : Finset C)
    (A : Finset (C × Fin k)) (B : Finset C) : ℝ :=
  tauCr n1t y1 y0 ω A - tauCbr m2t y1 y0 ω B

/-- [Nondegenerate arm sizes](goal): at least one cr-arm cluster and two cbr-arm clusters, and
both treatment buckets nonempty in both arms. -/
structure Sizes (C : Type*) [Fintype C] (k m1 n1t m2t : ℕ) : Prop where
  m1_pos : 1 ≤ m1
  m2_two : m1 + 2 ≤ Fintype.card C
  n1t_pos : 0 < n1t
  n1t_lt : n1t < m1 * k
  m2t_pos : 0 < m2t
  m2t_lt : m2t < Fintype.card C - m1

namespace Sizes

omit [DecidableEq C]

variable {m1 n1t m2t : ℕ} (h : Sizes C k m1 n1t m2t)
include h

theorem k_pos : 0 < k := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · have := h.n1t_lt; rw [hk, mul_zero] at this; omega
  · exact hk

theorem n1_two : 2 ≤ m1 * k := by have := h.n1t_pos; have := h.n1t_lt; omega

theorem M_two : 2 ≤ Fintype.card C := by have := h.m2_two; omega

theorem m1_le : m1 ≤ Fintype.card C := by have := h.m2_two; omega

theorem card_univ_ge : m1 ≤ (univ : Finset C).card := by rw [card_univ]; exact h.m1_le

end Sizes

omit [DecidableEq C] in
theorem card_crUnits {ω : Finset C} {m1 : ℕ} (hω : ω ∈ powersetCard m1 (univ : Finset C)) :
    (crUnits k ω).card = m1 * k := by
  rw [crUnits, card_clusterUnits, (mem_powersetCard.mp hω).2]

theorem card_cbrClusters {ω : Finset C} {m1 : ℕ} (hω : ω ∈ powersetCard m1 (univ : Finset C)) :
    (cbrClusters ω).card = Fintype.card C - m1 := by
  rw [cbrClusters, card_sdiff_of_subset (subset_univ _), card_univ, (mem_powersetCard.mp hω).2]

/-! ### Nested averages -/

section Nested

variable {β γ : Type*}

/-- Means add over independent samples. -/
theorem nested_mean_add {s : Finset β} {r : ℕ} {t : Finset γ} {q : ℕ} (hr : r ≤ s.card)
    (hq : q ≤ t.card) (f : Finset β → ℝ) (g : Finset γ → ℝ) :
    subsetAvg s r (fun A => subsetAvg t q (fun B => f A + g B)) =
      subsetAvg s r f + subsetAvg t q g := by
  have : ∀ A, subsetAvg t q (fun B => f A + g B) = f A + subsetAvg t q g := fun A => by
    rw [subsetAvg_add, subsetAvg_const hq]
  simp_rw [this]
  rw [subsetAvg_add, subsetAvg_const hr]

/-- The second moment about `μ` of a nested average splits into the second moment about the
mean `m` plus `(m - μ)²`. -/
theorem nested_sq_split {s : Finset β} {r : ℕ} {t : Finset γ} {q : ℕ} (hr : r ≤ s.card)
    (hq : q ≤ t.card) (G : Finset β → Finset γ → ℝ) (μ : ℝ) :
    subsetAvg s r (fun A => subsetAvg t q (fun B => (G A B - μ) ^ 2)) =
      subsetAvg s r (fun A => subsetAvg t q (fun B =>
        (G A B - subsetAvg s r (fun A => subsetAvg t q (G A))) ^ 2)) +
        (subsetAvg s r (fun A => subsetAvg t q (G A)) - μ) ^ 2 := by
  set m := subsetAvg s r (fun A => subsetAvg t q (G A))
  have hpt : ∀ A B, (G A B - μ) ^ 2 = (G A B - m) ^ 2 + (2 * (m - μ)) * G A B + (μ ^ 2 - m ^ 2) :=
    fun A B => by ring
  have hin : ∀ A, subsetAvg t q (fun B => (G A B - μ) ^ 2) =
      subsetAvg t q (fun B => (G A B - m) ^ 2) + (2 * (m - μ)) * subsetAvg t q (G A) +
        (μ ^ 2 - m ^ 2) := fun A => by
    simp_rw [hpt]
    rw [subsetAvg_add, subsetAvg_add, subsetAvg_const_mul, subsetAvg_const hq]
  simp_rw [hin]
  rw [subsetAvg_add, subsetAvg_add, subsetAvg_const_mul, subsetAvg_const hr]
  ring

end Nested

/-- **The law of total variance for the hierarchical design.** [`Var(F)` is the average over
`ω` of the conditional variance plus the variance of the conditional mean](goal). -/
theorem hierVar_eq_total {m1 n1t m2t : ℕ} (h : Sizes C k m1 n1t m2t)
    (F : Finset C → Finset (C × Fin k) → Finset C → ℝ) :
    hierVar k m1 n1t m2t F =
      subsetAvg univ m1 (fun ω =>
        subsetAvg (crUnits k ω) n1t (fun A => subsetAvg (cbrClusters ω) m2t (fun B =>
          (F ω A B - subsetAvg (crUnits k ω) n1t
            (fun A => subsetAvg (cbrClusters ω) m2t (F ω A))) ^ 2)) +
        (subsetAvg (crUnits k ω) n1t (fun A => subsetAvg (cbrClusters ω) m2t (F ω A)) -
          hierE k m1 n1t m2t F) ^ 2) := by
  unfold hierVar
  conv_lhs => unfold hierE
  refine subsetAvg_congr _ _ fun ω hω => ?_
  exact nested_sq_split (by rw [card_crUnits hω]; exact h.n1t_lt.le)
    (by rw [card_cbrClusters hω]; exact h.m2t_lt.le) (F ω) _

/-! ### The conditional mean of `Δ` and Theorem 1's first display -/

/-- The [cluster totals of the unit effects](goal), `τ⁺_c = Y⁺_c(1) - Y⁺_c(0)`. -/
noncomputable def tauPlus (y1 y0 : C × Fin k → ℝ) (c : C) : ℝ :=
  clusterTotal y1 c - clusterTotal y0 c

/-- [The mean of `Δ` given the arms `ω`](goal): the average effect over the cr arm minus that
over the cbr arm. -/
noncomputable def condMean (k m1 : ℕ) (y1 y0 : C × Fin k → ℝ) (ω : Finset C) : ℝ :=
  (∑ c ∈ ω, tauPlus y1 y0 c) / ((m1 : ℝ) * k) -
    (∑ c ∈ cbrClusters ω, tauPlus y1 y0 c) / (((Fintype.card C : ℝ) - m1) * k)

theorem inner_mean_delta {m1 n1t m2t : ℕ} (h : Sizes C k m1 n1t m2t) (y1 y0 : C × Fin k → ℝ)
    {ω : Finset C} (hω : ω ∈ powersetCard m1 (univ : Finset C)) :
    subsetAvg (crUnits k ω) n1t (fun A => subsetAvg (cbrClusters ω) m2t
      (delta n1t m2t y1 y0 ω A)) = condMean k m1 y1 y0 ω := by
  have hcr := card_crUnits (k := k) hω
  have hcbr := card_cbrClusters hω
  unfold delta
  simp_rw [sub_eq_add_neg (tauCr _ _ _ _ _)]
  rw [nested_mean_add (by rw [hcr]; exact h.n1t_lt.le) (by rw [hcbr]; exact h.m2t_lt.le),
    subsetAvg_neg]
  unfold tauCr tauCbr
  rw [subsetAvg_dimOn h.n1t_pos (by rw [hcr]; exact h.n1t_lt), subsetAvg_const_mul,
    subsetAvg_dimOn h.m2t_pos (by rw [hcbr]; exact h.m2t_lt), hcr, hcbr]
  unfold condMean tauPlus crUnits
  rw [sum_clusterUnits, sum_clusterUnits, sum_sub_distrib, sum_sub_distrib,
    Nat.cast_sub h.m1_le]
  push_cast
  have hmM : (m1 : ℝ) + 2 ≤ Fintype.card C := by exact_mod_cast h.m2_two
  have hm : (1 : ℝ) ≤ m1 := by exact_mod_cast h.m1_pos
  have hk : (0 : ℝ) < k := by exact_mod_cast h.k_pos
  have h1 : (Fintype.card C : ℝ) - m1 ≠ 0 := by linarith
  have h2 : (m1 : ℝ) ≠ 0 := by linarith
  field_simp
  ring

/-- **Theorem 1, first display.** Under no interference, with balanced clusters and
[nondegenerate arms](hyp:h), [`E(Δ) = 0`](goal). -/
theorem hierE_delta {m1 n1t m2t : ℕ} (h : Sizes C k m1 n1t m2t) (y1 y0 : C × Fin k → ℝ) :
    hierE k m1 n1t m2t (delta n1t m2t y1 y0) = 0 := by
  unfold hierE
  rw [subsetAvg_congr _ _ fun ω hω => inner_mean_delta h y1 y0 hω]
  unfold condMean cbrClusters
  have hsd : ∀ ω : Finset C, ∑ c ∈ univ \ ω, tauPlus y1 y0 c =
      ∑ c, tauPlus y1 y0 c - ∑ c ∈ ω, tauPlus y1 y0 c := fun ω => by
    rw [sum_sdiff_eq_sub (subset_univ ω)]
  simp_rw [hsd]
  rw [subsetAvg_sub, subsetAvg_div_const, subsetAvg_div_const, subsetAvg_sub,
    subsetAvg_const h.card_univ_ge, subsetAvg_sum_mem h.card_univ_ge, card_univ]
  have hM : (2 : ℝ) ≤ Fintype.card C := by exact_mod_cast h.M_two
  have hm : (1 : ℝ) ≤ m1 := by exact_mod_cast h.m1_pos
  have hmM : (m1 : ℝ) + 2 ≤ Fintype.card C := by exact_mod_cast h.m2_two
  have hk : (0 : ℝ) < k := by exact_mod_cast h.k_pos
  have h1 : (Fintype.card C : ℝ) - m1 ≠ 0 := by linarith
  have h2 : (m1 : ℝ) ≠ 0 := by linarith
  have h3 : (Fintype.card C : ℝ) ≠ 0 := by linarith
  field_simp
  ring

end ExperimentLib.PougetAbadieEtAl
