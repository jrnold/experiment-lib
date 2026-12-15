/-
M12a, M12c: when cluster randomization reduces bias.

Eckles, Karrer & Ugander (2017, arXiv 1404.7530) Theorem 2.1 and Holtz et al. (2025,
Management Science 71(1)) Proposition 1, for the Horvitz–Thompson estimator under a
general linear outcome model `Y_i(z) = a_i + ∑_j B_ij z_j`, together with Holtz et al.'s
cluster-quality measure (Definition 1) and a counterexample to their Proposition 2.
See `docs/notes/eku-holtz-proof-check.md`.
-/
module

public import ExperimentLib.Results.LinearInterference
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]

/-- [Holtz et al.'s cluster quality](goal) `Q_C(B) = |∑_{i,j} B_ij 1[C(i) ≠ C(j)]|` (smaller
is better). -/
def quality {C' : Type*} [DecidableEq C'] (B : U → U → ℝ) (clus : U → C') : ℝ :=
  |cutMass B clus|

omit [Fintype U] [DecidableEq U] in
/-- If [one clustering](hyp:clus₂) [coarsens another](hyp:hc) and spillovers are
[one-signed](hyp:hB), the coarser clustering cuts no more interference mass in absolute
value. -/
theorem abs_cutMass_antitone {C₁ C₂ : Type*} [DecidableEq C₁] [DecidableEq C₂]
    [Fintype U] (B : U → U → ℝ) (hB : OneSignedSpillovers B)
    (clus₁ : U → C₁) (clus₂ : U → C₂) (hc : ∀ i j, clus₁ i = clus₁ j → clus₂ i = clus₂ j) :
    |cutMass B clus₂| ≤ |cutMass B clus₁| := by
  unfold cutMass
  rcases hB with hB | hB
  · -- Nonnegative spillovers: `0 ≤ term₂ ≤ term₁` entrywise.
    have h0 : ∀ i j, 0 ≤ (if clus₂ i = clus₂ j then 0 else B i j) := fun i j => by
      split_ifs with h
      · exact le_rfl
      · exact hB i j (fun e => h (e ▸ rfl))
    have hle : ∀ i j, (if clus₂ i = clus₂ j then 0 else B i j)
        ≤ (if clus₁ i = clus₁ j then 0 else B i j) := fun i j => by
      by_cases h1 : clus₁ i = clus₁ j
      · simp [h1, hc i j h1]
      · by_cases h2 : clus₂ i = clus₂ j
        · simp only [h1, h2, if_true, if_false]
          exact hB i j (fun e => h1 (e ▸ rfl))
        · simp [h1, h2]
    have hs0 : 0 ≤ ∑ i, ∑ j, (if clus₂ i = clus₂ j then 0 else B i j) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => h0 i j
    have hsle : ∑ i, ∑ j, (if clus₂ i = clus₂ j then 0 else B i j)
        ≤ ∑ i, ∑ j, (if clus₁ i = clus₁ j then 0 else B i j) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hle i j
    rw [abs_of_nonneg hs0, abs_of_nonneg (hs0.trans hsle)]
    exact hsle
  · -- Nonpositive spillovers: `term₁ ≤ term₂ ≤ 0` entrywise.
    have h0 : ∀ i j, (if clus₂ i = clus₂ j then 0 else B i j) ≤ 0 := fun i j => by
      split_ifs with h
      · exact le_rfl
      · exact hB i j (fun e => h (e ▸ rfl))
    have hle : ∀ i j, (if clus₁ i = clus₁ j then 0 else B i j)
        ≤ (if clus₂ i = clus₂ j then 0 else B i j) := fun i j => by
      by_cases h1 : clus₁ i = clus₁ j
      · simp [h1, hc i j h1]
      · by_cases h2 : clus₂ i = clus₂ j
        · simp only [h1, h2, if_true, if_false]
          exact hB i j (fun e => h1 (e ▸ rfl))
        · simp [h1, h2]
    have hs0 : ∑ i, ∑ j, (if clus₂ i = clus₂ j then 0 else B i j) ≤ 0 :=
      Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => h0 i j
    have hsle : ∑ i, ∑ j, (if clus₁ i = clus₁ j then 0 else B i j)
        ≤ ∑ i, ∑ j, (if clus₂ i = clus₂ j then 0 else B i j) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hle i j
    rw [abs_of_nonpos hs0, abs_of_nonpos (hsle.trans hs0)]
    linarith

omit [DecidableEq U] in
/-- **Coarsening never increases bias.** With [one-signed spillovers](hyp:hB), if
[a clustering](hyp:clus₂) [coarsens another](hyp:hc) (units together in `clus₁` stay
together in `clus₂`), then its Horvitz–Thompson estimator has no larger absolute bias,
for every [treatment probability strictly between zero and one](hyp:hp0,hp1). This
orders nested candidate menus (e.g. Louvain resolution levels) by bias without data. -/
theorem abs_bias_antitone_coarsen {C₁ C₂ : Type*} [Fintype C₁] [DecidableEq C₁]
    [Fintype C₂] [DecidableEq C₂] (a : U → ℝ) (B : U → U → ℝ) (hB : OneSignedSpillovers B)
    (clus₁ : U → C₁) (clus₂ : U → C₂) (hc : ∀ i j, clus₁ i = clus₁ j → clus₂ i = clus₂ j)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    |(design (C := C₂) p hp0.le hp1.le).E (tauHat p clus₂ (linB a B)) - gate (linB a B)|
      ≤ |(design (C := C₁) p hp0.le hp1.le).E (tauHat p clus₁ (linB a B))
          - gate (linB a B)| := by
  rw [bias_linB clus₁ a B p hp0 hp1, bias_linB clus₂ a B p hp0 hp1, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_cutMass_antitone B hB clus₁ clus₂ hc) (abs_nonneg _)

omit [DecidableEq U] in
/-- **Eckles et al. Theorem 2.1 and Holtz et al. Proposition 1.** With [one-signed
spillovers](hyp:hB), Bernoulli(`p`) cluster randomization under [any
clustering](hyp:clus) has no larger absolute Horvitz–Thompson bias than independent
Bernoulli(`p`) assignment (the clustering `id`), for every [`p` strictly between zero and
one](hyp:hp0,hp1). Neither Eckles et al.'s monotonicity assumption nor Holtz et al.'s
condition on the diagonal is needed. -/
theorem abs_bias_le_indep [DecidableEq U] (clus : U → C) (a : U → ℝ) (B : U → U → ℝ)
    (hB : OneSignedSpillovers B) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    |(design (C := C) p hp0.le hp1.le).E (tauHat p clus (linB a B)) - gate (linB a B)|
      ≤ |(design (C := U) p hp0.le hp1.le).E (tauHat p id (linB a B))
          - gate (linB a B)| :=
  abs_bias_antitone_coarsen a B hB id clus (fun i j h => by rw [show i = j from h]) p hp0 hp1

/-- **The sign condition can't be dropped.** With [mixed-sign
spillovers](goal) on three units, clustering units 0 and 1 together gives absolute bias
`1/3` at `p = 1/2`, while independent assignment is unbiased. -/
theorem mixed_sign_counterexample :
    let B : Fin 3 → Fin 3 → ℝ := ![![1, 1, -1], ![0, 1, 0], ![0, 0, 1]]
    let clus : Fin 3 → Fin 2 := ![0, 0, 1]
    |(design (C := Fin 2) (1 / 2) (by norm_num) (by norm_num)).E
        (tauHat (1 / 2) clus (linB 0 B)) - gate (linB 0 B)| = 1 / 3 ∧
    (design (C := Fin 3) (1 / 2) (by norm_num) (by norm_num)).E
        (tauHat (1 / 2) id (linB 0 B)) - gate (linB 0 B) = 0 := by
  intro B clus
  rw [bias_linB clus 0 B (1 / 2) (by norm_num) (by norm_num),
    bias_linB id 0 B (1 / 2) (by norm_num) (by norm_num)]
  simp only [cutMass, Fin.sum_univ_three, B, clus]
  simp [Fin.ext_iff]

/-! ### M12c: Holtz et al. Proposition 2 -/

/-- **Holtz et al. Proposition 2 is false.** Its hypotheses hold (entries in `[0,1]`,
`P_ij = f(B_ij)` with `f(x) = x²` convex and increasing on `[0,1]`), and the proxy
ranks [clustering C1](goal) at least as well as C2, yet C1 has strictly worse quality
under the true interference matrix `B`. -/
theorem holtz_convex_proxy_counterexample :
    let B : Fin 4 → Fin 4 → ℝ :=
      ![![0, 0.6, 1, 0], ![0, 0, 0, 0.1], ![0, 0, 0, 0.6], ![0, 0, 0, 0]]
    let P : Fin 4 → Fin 4 → ℝ := fun i j => (B i j) ^ 2
    let C1 : Fin 4 → Fin 2 := ![0, 1, 0, 1]
    let C2 : Fin 4 → Fin 2 := ![0, 0, 1, 1]
    (∀ i j, B i j ∈ Set.Icc (0 : ℝ) 1) ∧
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x : ℝ => x ^ 2) ∧
    MonotoneOn (fun x : ℝ => x ^ 2) (Set.Icc (0 : ℝ) 1) ∧
    quality P C1 ≤ quality P C2 ∧ quality B C2 < quality B C1 := by
  intro B P C1 C2
  refine ⟨?_, (convexOn_pow 2).subset Set.Icc_subset_Ici_self (convex_Icc 0 1), ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [B] <;> norm_num
  · intro x hx y _ hxy
    exact pow_le_pow_left₀ hx.1 hxy 2
  · simp [quality, cutMass, Fin.sum_univ_four, P, B, C1, C2]
    norm_num
  · simp [quality, cutMass, Fin.sum_univ_four, B, C1, C2]
    norm_num

omit [DecidableEq U] in
/-- Quality scales with [a positive multiple](hyp:hc) of the interference matrix. -/
lemma quality_const_mul {C' : Type*} [DecidableEq C'] (B : U → U → ℝ) (c : ℝ) (hc : 0 < c)
    (clus : U → C') : quality (fun i j => c * B i j) clus = c * quality B clus := by
  have : cutMass (fun i j => c * B i j) clus = c * cutMass B clus := by
    simp only [cutMass, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [quality, quality, this, abs_mul, abs_of_pos hc]

omit [DecidableEq U] in
/-- The correct version of Proposition 2: a proxy that is [a positive
multiple](hyp:hc) of the interference matrix ranks clusterings exactly as the matrix
does. -/
theorem quality_order_linear_proxy {C₁ C₂ : Type*} [DecidableEq C₁] [DecidableEq C₂]
    (B : U → U → ℝ) (c : ℝ) (hc : 0 < c) (clus₁ : U → C₁) (clus₂ : U → C₂) :
    quality (fun i j => c * B i j) clus₁ ≤ quality (fun i j => c * B i j) clus₂
      ↔ quality B clus₁ ≤ quality B clus₂ := by
  rw [quality_const_mul B c hc clus₁, quality_const_mul B c hc clus₂]
  exact mul_le_mul_iff_of_pos_left hc

end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib

@[deprecated (since := "2026-12-13")]
alias holtz_prop2_counterexample := holtz_convex_proxy_counterexample

end ExperimentLib
