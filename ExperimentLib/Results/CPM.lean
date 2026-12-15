/-
M10: pair-sum identities, and the Constant Potts Model (CPM) form of the linearized design
objective (`docs/notes/optimizing-clusters-brainstorm.md` §1).

Both terms of the HT / difference-in-means design objective
`F = φ² b_n² + σ²/(n p(1−p)) · (1 − ρ + ρ ∑_k n_k²/n)` are sums over same-cluster pairs:

- `b_n = conn − (1/n) ∑_{i<j same} a'_ij` with `a'_ij = A_ij (1/|N_i| + 1/|N_j|)`;
- `∑_k n_k² = n + 2 · #{i < j same}`.

Linearizing `b_n² ≈ 2 b₀ b_n − b₀²` turns `F` into a constant minus `(2φ² b₀/n)` times the CPM
quality `Q_γ = ∑_{i<j same} (a'_ij − γ)` at `γ* = ρσ²/(n p(1−p) φ² b₀)`, so minimizing the
linearized objective is maximizing CPM quality. The linearization is a *minorant*:
`F = F_lin + φ²(b_n − b₀)²`, so a CPM step at `γ*(b₀)` need not decrease `F`.
-/
module

public import ExperimentLib.Results.SnipeVariance
@[expose] public section

open scoped BigOperators
open Finset

namespace ExperimentLib

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]

namespace Graph

variable (G : Graph U)

/-- The [share of units with at least one neighbor](goal), `b_n` of the singleton
clustering, for [a graph](hyp:G). -/
noncomputable def conn : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ((univ.filter (fun i => (G.N i).Nonempty)).card : ℝ)

/-- The [degree-normalized CPM weight](goal) `a'_ij = A_ij (1/|N_i| + 1/|N_j|)` of [a
graph](hyp:G), with clamped degrees. -/
noncomputable def aw (i j : U) : ℝ :=
  if j ∈ G.N i then 1 / G.degC i + 1 / G.degC j else 0

omit [Fintype U] in
lemma aw_symm (i j : U) : G.aw i j = G.aw j i := by
  unfold aw
  by_cases h : j ∈ G.N i
  · rw [if_pos h, if_pos ((G.symm i j).mp h), add_comm]
  · rw [if_neg h, if_neg (fun h' => h ((G.symm i j).mpr h'))]

omit [Fintype U] in
lemma aw_self (i : U) : G.aw i i = 0 := by simp [aw, G.irrefl i]

end Graph

section PairSums

variable (G : Graph U) (clus : U → C)

omit [DecidableEq U] in
/-- Over unordered pairs: for a symmetric function vanishing on the diagonal, the sum over
`i < j` is half the sum over all ordered pairs. -/
lemma sum_lt_eq_half [LinearOrder U] (f : U → U → ℝ) (hsymm : ∀ i j, f i j = f j i)
    (hdiag : ∀ i, f i i = 0) :
    ∑ i, ∑ j ∈ univ.filter (fun j => i < j), f i j = (1 / 2) * ∑ i, ∑ j, f i j := by
  have hsplit : ∀ i j, f i j = (if i < j then f i j else 0) + (if j < i then f j i else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, not_lt.mpr h.le]
    · subst h; simp [hdiag]
    · simp [h, not_lt.mpr h.le, hsymm i j]
  have hswap : ∑ i, ∑ j, (if j < i then f j i else 0) = ∑ i, ∑ j, (if i < j then f i j else 0) :=
    Finset.sum_comm
  have htot : ∑ i, ∑ j, f i j = 2 * ∑ i, ∑ j, (if i < j then f i j else 0) := by
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j]
    simp only [Finset.sum_add_distrib, hswap]
    ring
  rw [htot]
  simp only [Finset.sum_filter]
  ring

omit [Fintype C] in
/-- `∑_j [c(j) = c(i)] a'_ij` over ordered pairs is twice `∑_i (same-cluster neighbors)/|N_i|`. -/
lemma sum_same_aw :
    ∑ i, ∑ j, (if clus i = clus j then G.aw i j else 0)
      = 2 * ∑ i, (((G.N i).card : ℝ) - G.cut clus i) / G.degC i := by
  set X : U → U → ℝ := fun i j => if clus i = clus j ∧ j ∈ G.N i then 1 / G.degC i else 0
  have hsplit : ∀ i j, (if clus i = clus j then G.aw i j else 0) = X i j + X j i := by
    intro i j
    simp only [X, Graph.aw]
    by_cases hs : clus i = clus j
    · by_cases hn : j ∈ G.N i
      · have hn' : i ∈ G.N j := (G.symm i j).mp hn
        simp [hs, hn, hn']
      · have hn' : i ∉ G.N j := fun h => hn ((G.symm i j).mpr h)
        simp [hs, hn, hn']
    · simp [hs, Ne.symm hs]
  have hrow : ∀ i, ∑ j, X i j = (((G.N i).card : ℝ) - G.cut clus i) / G.degC i := by
    intro i
    have h1 : ∑ j, X i j = ∑ j ∈ G.N i, (if clus j = clus i then 1 / G.degC i else 0) := by
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun j => j ∈ G.N i)]
      have h0 : ∑ j ∈ univ.filter (fun j => j ∉ G.N i), X i j = 0 :=
        Finset.sum_eq_zero fun j hj => by
          simp [X, (Finset.mem_filter.mp hj).2]
      rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [X, hj, eq_comm]
    rw [h1, sum_same_cluster G clus i]
    ring
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => X j i), Finset.sum_congr rfl fun i _ => hrow i]
  ring

omit [Fintype C] in
/-- **`b_n` as a pair sum (ordered pairs).**
`b_n = conn − (1/(2n)) ∑_{i,j} [c(i) = c(j)] a'_ij`. -/
theorem bn_eq_conn_sub_pairs :
    G.bn clus = G.conn
      - (1 / (2 * (Fintype.card U : ℝ))) * ∑ i, ∑ j, (if clus i = clus j then G.aw i j else 0) := by
  rw [sum_same_aw]
  have hterm : ∀ i, ((G.N i).card : ℝ) / G.degC i = if (G.N i).Nonempty then 1 else 0 := by
    intro i
    split_ifs with hne
    · have h1 : (1 : ℝ) ≤ (G.N i).card := by exact_mod_cast hne.card_pos
      rw [Graph.degC, max_eq_right h1, div_self (by linarith)]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have hcut : ∀ i, (G.cut clus i : ℝ) / G.degC i
      = ((G.N i).card : ℝ) / G.degC i - (((G.N i).card : ℝ) - G.cut clus i) / G.degC i := by
    intro i; ring
  unfold Graph.bn Graph.conn
  rw [Finset.sum_congr rfl fun i _ => hcut i, Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_boole]
  ring

omit [Fintype C] in
/-- **`b_n` as a pair sum (the brainstorm's form).**
`b_n = conn − (1/n) ∑_{i<j, c(i) = c(j)} a'_ij`. -/
theorem bn_eq_conn_sub_unordered [LinearOrder U] :
    G.bn clus = G.conn
      - (1 / (Fintype.card U : ℝ)) *
          ∑ i, ∑ j ∈ univ.filter (fun j => i < j), (if clus i = clus j then G.aw i j else 0) := by
  have hsymm : ∀ i j, (if clus i = clus j then G.aw i j else 0)
      = (if clus j = clus i then G.aw j i else 0) := by
    intro i j
    by_cases h : clus i = clus j
    · rw [if_pos h, if_pos h.symm, G.aw_symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  rw [sum_lt_eq_half _ hsymm (fun i => by simp [G.aw_self]),
    bn_eq_conn_sub_pairs]
  ring

omit [DecidableEq U] in
/-- **`∑_k n_k²` as a pair sum (ordered pairs):** `∑_k n_k² = #{(i, j) : c(i) = c(j)}`. -/
theorem sum_sq_clusterSize_eq_pairs :
    ∑ c, (clusterSize clus c : ℝ) ^ 2 = ∑ i, ∑ j, (if clus i = clus j then (1 : ℝ) else 0) := by
  rw [sum_sum_same_cluster clus univ]
  rfl

/-- **`∑_k n_k²` as a pair sum (the brainstorm's form):** `∑_k n_k² = n + 2 · #{i < j same}`. -/
theorem sum_sq_clusterSize_eq_unordered [LinearOrder U] :
    ∑ c, (clusterSize clus c : ℝ) ^ 2
      = Fintype.card U
        + 2 * ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
            (if clus i = clus j then (1 : ℝ) else 0) := by
  set f : U → U → ℝ := fun i j => if clus i = clus j ∧ i ≠ j then 1 else 0
  have hoff : ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
      (if clus i = clus j then (1 : ℝ) else 0)
        = ∑ i, ∑ j ∈ univ.filter (fun j => i < j), f i j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => by
      have hij : i ≠ j := (Finset.mem_filter.mp hj).2.ne
      simp [f, hij]
  have hdiag : ∀ i j, (if clus i = clus j then (1 : ℝ) else 0)
      = f i j + (if i = j then 1 else 0) := by
    intro i j
    by_cases h : i = j
    · subst h; simp [f]
    · by_cases hc : clus i = clus j <;> simp [f, h, hc]
  rw [sum_sq_clusterSize_eq_pairs, hoff,
    sum_lt_eq_half f (fun i j => by
      simp only [f]
      by_cases h : clus i = clus j
      · by_cases hij : i = j
        · subst hij; rfl
        · rw [if_pos ⟨h, hij⟩, if_pos ⟨h.symm, Ne.symm hij⟩]
      · rw [if_neg (fun h' => h h'.1), if_neg (fun h' => h h'.1.symm)]) (fun i => by simp [f])]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hdiag i j]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

end PairSums

section CPM

variable [LinearOrder U] (G : Graph U) (clus : U → C)

/-- The [CPM quality](goal) `Q_γ = ∑_{i<j, c(i) = c(j)} (a'_ij − γ)` of [a clustering](hyp:clus)
on [a graph](hyp:G) with the degree-normalized weights, at [a resolution](hyp:γ). -/
noncomputable def cpmQ (γ : ℝ) : ℝ :=
  ∑ i, ∑ j ∈ univ.filter (fun j => i < j), (if clus i = clus j then G.aw i j - γ else 0)

/-- The [HT / difference-in-means design objective](goal)
`F = φ² b_n² + σ²/(n p(1−p)) · (1 − ρ + ρ ∑_k n_k²/n)`, with [spillover φ](hyp:φ),
[outcome variance σ²](hyp:σ2), [ICC ρ](hyp:ρ) and [treatment probability p](hyp:p). The
variance term is M4's `E_var_tauHat_centered`. -/
noncomputable def designObjective (φ σ2 ρ p : ℝ) : ℝ :=
  φ ^ 2 * G.bn clus ^ 2
    + σ2 / ((Fintype.card U : ℝ) * (p * (1 - p))) *
      (1 - ρ + ρ * (∑ c, (clusterSize clus c : ℝ) ^ 2) / (Fintype.card U : ℝ))

/-- The [linearized design objective](goal): `b_n²` replaced by its tangent
`2 b₀ b_n − b₀²` at [a reference cut share b₀](hyp:b0). -/
noncomputable def linObjective (φ σ2 ρ p b0 : ℝ) : ℝ :=
  φ ^ 2 * (2 * b0 * G.bn clus - b0 ^ 2)
    + σ2 / ((Fintype.card U : ℝ) * (p * (1 - p))) *
      (1 - ρ + ρ * (∑ c, (clusterSize clus c : ℝ) ^ 2) / (Fintype.card U : ℝ))

/-- The [design resolution](goal) `γ* = ρσ²/(n p(1−p) φ² b₀)`. -/
noncomputable def gammaStar (n φ σ2 ρ p b0 : ℝ) : ℝ := ρ * σ2 / (n * (p * (1 - p)) * φ ^ 2 * b0)

omit [LinearOrder U] in
/-- The linearization is a minorant, exact at `b_n = b₀`: `F = F_lin + φ²(b_n − b₀)²`. -/
theorem designObjective_eq_lin_add (φ σ2 ρ p b0 : ℝ) :
    designObjective G clus φ σ2 ρ p
      = linObjective G clus φ σ2 ρ p b0 + φ ^ 2 * (G.bn clus - b0) ^ 2 := by
  unfold designObjective linObjective
  ring

/-- **The linearized objective is a Constant Potts Model.** For [a nonzero spillover](hyp:hφ),
[a nonzero reference cut share](hyp:hb0), [a nonempty population](hyp:hU) and [a treatment
probability strictly between zero and one](hyp:hp0,hp1),
`F_lin = κ − (2φ² b₀/n) · Q_{γ*}`, where `κ = 2φ² b₀ conn − φ² b₀² + σ²/(n p(1−p))` does not
depend on the clustering. -/
theorem linObjective_eq_cpm (φ σ2 ρ p b0 : ℝ) (hφ : φ ≠ 0) (hb0 : b0 ≠ 0)
    (hU : 0 < Fintype.card U) (hp0 : 0 < p) (hp1 : p < 1) :
    linObjective G clus φ σ2 ρ p b0
      = (2 * φ ^ 2 * b0 * G.conn - φ ^ 2 * b0 ^ 2
          + σ2 / ((Fintype.card U : ℝ) * (p * (1 - p))))
        - 2 * φ ^ 2 * b0 / (Fintype.card U : ℝ) *
            cpmQ G clus (gammaStar (Fintype.card U) φ σ2 ρ p b0) := by
  have hn : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast hU.ne'
  have hp : p ≠ 0 := hp0.ne'
  have h1p : 1 - p ≠ 0 := by linarith
  have hQ : cpmQ G clus (gammaStar (Fintype.card U) φ σ2 ρ p b0)
      = ∑ i, ∑ j ∈ univ.filter (fun j => i < j), (if clus i = clus j then G.aw i j else 0)
        - gammaStar (Fintype.card U) φ σ2 ρ p b0 *
          ∑ i, ∑ j ∈ univ.filter (fun j => i < j), (if clus i = clus j then (1 : ℝ) else 0) := by
    unfold cpmQ
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  unfold linObjective
  rw [hQ, bn_eq_conn_sub_unordered G clus, sum_sq_clusterSize_eq_unordered clus]
  unfold gammaStar
  field_simp
  ring

/-- **Minimizing the linearized objective is maximizing CPM quality.** With [a nonzero
spillover](hyp:hφ) and [a positive reference cut share](hyp:hb0), for any two clusterings
[`clus`](hyp:clus) and [`clus'`](hyp:clus'), `F_lin(clus) ≤ F_lin(clus')` iff
`Q_{γ*}(clus') ≤ Q_{γ*}(clus)`. -/
theorem linObjective_le_iff_cpmQ_le (clus' : U → C) (φ σ2 ρ p b0 : ℝ) (hφ : φ ≠ 0)
    (hb0 : 0 < b0) (hU : 0 < Fintype.card U) (hp0 : 0 < p) (hp1 : p < 1) :
    linObjective G clus φ σ2 ρ p b0 ≤ linObjective G clus' φ σ2 ρ p b0
      ↔ cpmQ G clus' (gammaStar (Fintype.card U) φ σ2 ρ p b0)
          ≤ cpmQ G clus (gammaStar (Fintype.card U) φ σ2 ρ p b0) := by
  rw [linObjective_eq_cpm G clus φ σ2 ρ p b0 hφ hb0.ne' hU hp0 hp1,
    linObjective_eq_cpm G clus' φ σ2 ρ p b0 hφ hb0.ne' hU hp0 hp1]
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast hU
  have hk : 0 < 2 * φ ^ 2 * b0 / (Fintype.card U : ℝ) := by
    have : 0 < φ ^ 2 := by positivity
    positivity
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have := mul_lt_mul_of_pos_left hlt hk
    linarith
  · intro h
    have := mul_le_mul_of_nonneg_left h hk.le
    linarith

end CPM

end ExperimentLib
