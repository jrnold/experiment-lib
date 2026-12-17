/-
Non-vacuity witnesses for Wang, Bakhitov & Coey (arXiv:2410.09267v2).

The experiment `Seq.E n`: `n + 1` analysis units, each with two private randomization units. Unit
`a`'s edge to `(a, 0)` is an anchor (it always exists); its edge to `(a, 1)` forms iff
`T_{(a,1)} = 1`, so the graph is genuinely endogenous (`Seq.endogenous`) and `r`-driven. Weights
`w = 1/2` on both edges, instrument `u = 𝟙[(a, 0)]`, `α = 0`, `β = 1`, `p = 1/2`.

* `Seq.hyp`: every hypothesis of Theorem 2 (with `W_l = W_h = M = 1`), hence of Theorem 1.
* `Seq.muA_eq`: each summand is `4(T₀ + T₁)(T₀ − 1/2)(1/2 + T₁)`, with mean `1` and variance
  `21/2` (`Seq.E_muA`, `Seq.var_muA`); `Seq.nvar`: `n_a Var μ̂ = 21/2` exactly.
* `E_muHat_eq_tte_seq`: `E μ̂ = μ = 1`. `eventually_kolmogorov_dist_muHat_le_seq`: every hypothesis
  of `eventually_kolmogorov_dist_muHat_le` holds (`d_𝒜 = 2`, `d_𝓡 = 1`, `c = 21/2`, `2¹⁰/n_a → 0`),
  so the Kolmogorov distance tends to zero. `var_muHat_le_seq`: Theorem 2 (i)'s bound at this
  experiment.
* `E_muHatUni_eq_tte_uni`: the hypotheses of Corollary 1 hold on a two-unit unipartite graph.
-/
module

public import ExperimentLib.Papers.WangBakhitovCoey.Consistency

@[expose] public section

open scoped BigOperators Topology
open Finset Filter MeasureTheory ProbabilityTheory
open Causalean.Experimentation.DesignBased

set_option linter.unusedSectionVars false

namespace ExperimentLib
namespace WangBakhitovCoey

open Bipartite (ind ind_true ind_false)

/-- Expectation of a function of two distinct coordinates under Bernoulli(`p`). -/
lemma E_pair {R : Type*} [Fintype R] [DecidableEq R] {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {i j : R} (hij : i ≠ j) (g : Bool → Bool → ℝ) :
    (bern p h0 h1).E (fun z => g (z i) (z j))
      = p * (p * g true true + (1 - p) * g true false)
        + (1 - p) * (p * g false true + (1 - p) * g false false) := by
  have hpt : ∀ z : R → Bool, g (z i) (z j)
      = ind (z i) * g true (z j) + (1 - ind (z i)) * g false (z j) := by
    intro z; cases z i <;> simp
  rw [(bern p h0 h1).E_congr hpt, FiniteDesign.E_add]
  have e1 := FiniteDesign.E_prod_apply₂ (fun _ : R => coinDesign p h0 h1) hij ind (g true)
  have e2 := FiniteDesign.E_prod_apply₂ (fun _ : R => coinDesign p h0 h1) hij
    (fun b => 1 - ind b) (g false)
  beta_reduce at e1 e2
  change (prodDesign fun _ : R => coinDesign p h0 h1).E _
      + (prodDesign fun _ : R => coinDesign p h0 h1).E _ = _
  rw [e1, e2, coinDesign_E, coinDesign_E, coinDesign_E, coinDesign_E]
  simp

namespace Seq

variable (n : ℕ)

/-- Analysis units. -/
abbrev Au := Fin (n + 1)
/-- Randomization units: two private ones per analysis unit. -/
abbrev Ru := Fin (n + 1) × Fin 2

/-- The edge to `(a, 0)` always exists; the edge to `(a, 1)` exists iff `T_{(a,1)} = 1`. -/
def E : Au n → Ru n → (Ru n → Bool) → Bool := fun a r z =>
  if r.1 = a then (if r.2 = 0 then true else z r) else false

/-- The anchor graph `{(a, (a, 0))}`. -/
def G : Au n → Ru n → Bool := fun a r => decide (r = (a, 0))

/-- `w = 1/2` on `a`'s two randomization units. -/
noncomputable def w : Au n → Ru n → ℝ := fun a r => if r.1 = a then 1 / 2 else 0

/-- `u = 𝟙[(a, 0)]`. -/
def u : Au n → Ru n → ℝ := fun a r => if r = (a, 0) then 1 else 0

/-- The design Bernoulli(1/2). -/
noncomputable abbrev P : FiniteDesign (Ru n → Bool) :=
  bern (R := Ru n) (1 / 2 : ℝ) (by norm_num) (by norm_num)

variable {n}

lemma endogenous : E n 0 (0, 1) (fun _ => true) ≠ E n 0 (0, 1) (fun _ => false) := by
  simp [E]

lemma sum_block (a : Au n) (f : Ru n → ℝ) (hf : ∀ r : Ru n, r.1 ≠ a → f r = 0) :
    ∑ r, f r = f (a, 0) + f (a, 1) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · exact Fin.sum_univ_two _
  · intro b _ hb
    exact Finset.sum_eq_zero fun k _ => hf (b, k) hb
  · intro h; exact absurd (Finset.mem_univ a) h

lemma Rset_eq (a : Au n) : Rset (E n) a = {(a, 0), (a, 1)} := by
  ext ⟨b, k⟩
  fin_cases k <;> by_cases hb : b = a <;> simp [Rset, E, one, hb]

lemma card_Rset (a : Au n) : (Rset (E n) a).card = 2 := by
  rw [Rset_eq]
  exact Finset.card_pair (by simp)

lemma Aset_eq (r : Ru n) : Aset (E n) r = {r.1} := by
  ext a
  rcases r with ⟨b, k⟩
  by_cases hb : b = a
  · subst hb; fin_cases k <;> simp [Aset, E, one]
  · fin_cases k <;> simp [Aset, E, one, hb, Ne.symm hb]

lemma card_Aset (r : Ru n) : (Aset (E n) r).card = 1 := by
  rw [Aset_eq]; simp

lemma xExp_eq (a : Au n) (z : Ru n → Bool) :
    xExp (E n) (w n) a z = (ind (z (a, 0)) + ind (z (a, 1))) / 2 := by
  unfold xExp
  rw [sum_block a _ (fun r hr => by simp [w, hr])]
  cases z (a, 0) <;> cases h : z (a, 1) <;> simp [E, w, h] <;> norm_num

lemma hyp : ConsistencyHyp (E n) (G n) (w n) (u n) (fun _ => 0) (fun _ => 1) (1 / 2) 1 1 1 where
  rd := by
    intro a r z z' h
    simp only [E, h]
  anchor := by
    intro a r hr
    simp only [G, decide_eq_true_eq] at hr
    subst hr; simp [E]
  hu := by
    intro a r hr
    simp only [u] at hr
    simp only [G, decide_eq_true_eq]
    by_contra h; exact hr (if_neg h)
  p0 := by norm_num
  p1 := by norm_num
  u0 := by intro a r; unfold u; split_ifs <;> norm_num
  V := fun a => ⟨(a, 0), by simp [u]⟩
  Wl0 := by norm_num
  wl := by
    intro a r hr
    have : r = (a, 0) := by by_contra h; exact hr (by simp [u, h])
    subst this
    rw [card_Rset]; simp [w]
  wh := by
    intro a r hr
    have : r.1 = a := by by_contra h; simp [E, h] at hr
    rw [card_Rset]; simp [w, this]
  yM := by
    intro a z
    simp only [yLin, zero_add, one_mul, xExp_eq]
    rw [abs_le]
    cases z (a, 0) <;> cases z (a, 1) <;> simp <;> norm_num

/-- The common summand `4(T₀ + T₁)(T₀ − 1/2)(1/2 + T₁)`. -/
noncomputable def g (b₀ b₁ : Bool) : ℝ :=
    4 * (ind b₀ + ind b₁) * (ind b₀ - 1 / 2) * (1 / 2 + ind b₁)

lemma muA_eq (a : Au n) (z : Ru n → Bool) :
    muA (P n) (1 / 2) (E n) (G n) (w n) (u n) (fun _ => 0)
        (fun _ => 1) a z = g (z (a, 0)) (z (a, 1)) := by
  unfold muA
  rw [betaHat_eq hyp]
  have hu1 : ∑ r, u n a r * (ind (z r) - 1 / 2) = ind (z (a, 0)) - 1 / 2 := by
    rw [sum_block a _ (fun r hr => by simp [u, Prod.ext_iff, hr])]
    simp [u]
  have hwu : ∑ r, w n a r * u n a r = 1 / 2 := by
    rw [sum_block a _ (fun r hr => by simp [w, hr])]
    simp [w, u]
  have hW : WHat (1 / 2) (E n) (w n) (cAnchor (G n)) a z = 1 / 2 + ind (z (a, 1)) := by
    unfold WHat
    rw [sum_block a _ (fun r hr => by simp [w, hr, cAnchor, G, Prod.ext_iff])]
    cases h : z (a, 1) <;> simp [E, w, cAnchor, G, h]
  rw [hu1, hwu, hW]
  simp only [yLin, zero_add, one_mul, xExp_eq, g]
  field_simp
  ring

lemma E_muA (a : Au n) :
    (P n).E
      (muA (P n) (1 / 2) (E n) (G n) (w n) (u n) (fun _ => 0)
        (fun _ => 1) a) = 1 := by
  rw [FiniteDesign.E_congr _ (muA_eq a), E_pair _ _ (by simp) g]
  simp [g]; norm_num

lemma E_muA_sq (a : Au n) :
    (P n).E (fun z =>
      (muA (P n) (1 / 2) (E n) (G n) (w n) (u n) (fun _ => 0)
        (fun _ => 1) a z) ^ 2) = 23 / 2 := by
  rw [FiniteDesign.E_congr _ (fun z => by rw [muA_eq a]),
    E_pair _ _ (by simp) (fun b₀ b₁ => g b₀ b₁ ^ 2)]
  simp [g]; norm_num

lemma var_muA (a : Au n) :
    (P n).Var
      (muA (P n) (1 / 2) (E n) (G n) (w n) (u n) (fun _ => 0)
        (fun _ => 1) a) = 21 / 2 := by
  rw [FiniteDesign.Var_eq, E_muA_sq, E_muA]; norm_num

/-- **`n_a Var μ̂ = 21/2`** for every `n`. -/
theorem nvar :
    (Fintype.card (Au n) : ℝ) * (P n).Var
      (muHat (P n) (1 / 2) (E n) (w n) (u n) (cAnchor (G n))
        (yLin (E n) (w n) (fun _ => 0) (fun _ => 1))) = 21 / 2 := by
  set X := muA (P n) (1 / 2) (E n) (G n) (w n) (u n) (fun _ => 0) (fun _ => 1)
  have hmu : muHat (P n) (1 / 2) (E n) (w n) (u n) (cAnchor (G n))
      (yLin (E n) (w n) (fun _ => 0) (fun _ => 1))
      = fun z => (1 / (Fintype.card (Au n) : ℝ)) * ∑ a, (1 : ℝ) * X a z := by
    funext z; simp [muHat, X, muA]
  rw [hmu, FiniteDesign.Var_const_mul, FiniteDesign.Var_linear_comb]
  have hcov : ∀ a b : Au n, a ≠ b → (P n).Cov (X a) (X b) = 0 := by
    intro a b hab
    refine Statistics.DesignBased.Cov_eq_zero_of_disjoint
      (fun _ : Ru n => coinDesign (1 / 2) _ _) ?_
      (muA_reads hyp a) (muA_reads hyp b)
    rw [Rset_eq, Rset_eq]
    simp [Finset.disjoint_left, hab]
  have hrow : ∀ a : Au n, ∑ b, (1 : ℝ) * 1 * (P n).Cov (X a) (X b) = 21 / 2 := by
    intro a
    rw [Finset.sum_eq_single a (fun b _ hb => by rw [hcov a b (Ne.symm hb)]; ring)
      (fun h => absurd (Finset.mem_univ a) h)]
    rw [FiniteDesign.Cov_self, var_muA]; ring
  rw [Finset.sum_congr rfl fun a _ => hrow a]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (0 : ℝ) < Fintype.card (Au n) := by exact_mod_cast Fintype.card_pos
  field_simp

/-- The witness as a sequence of experiments. -/
noncomputable def exp (n : ℕ) : Exp where
  A := Au n
  R := Ru n
  E := E n
  G := G n
  w := w n
  u := u n
  α := fun _ => 0
  β := fun _ => 1

end Seq

open WangBakhitovCoey.Seq in
/-- **Witness for Theorem 1.** At [the endogenous experiment `Seq`](goal), every hypothesis of
`E_muHat_eq` holds and `E μ̂ = μ = 1`. -/
theorem E_muHat_eq_tte_seq (n : ℕ) :
    (P n).E
        (muHat (P n) (1 / 2) (E n) (w n) (u n) (cAnchor (G n))
          (yLin (E n) (w n) (fun _ => 0) (fun _ => 1)))
      = tte (yLin (E n) (w n) (fun _ => 0) (fun _ => 1))
      ∧ tte (yLin (E n) (w n) (fun _ => 0) (fun _ => 1)) = 1 := by
  have h := (hyp (n := n))
  refine ⟨?_, ?_⟩
  · rw [E_muHat_eq h.rd h.anchor h.p0 h.p1 _ _ h.hu (fun a => (h.sumWU_pos a).ne'), tte_linear]
  · rw [tte_linear]
    have hW : ∀ a, W1 (E n) (w n) a = 1 := by
      intro a
      unfold W1
      rw [sum_block a _ (fun r hr => by simp [w, hr])]
      simp [w, E, one]; norm_num
    simp only [hW, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have : (0 : ℝ) < Fintype.card (Au n) := by exact_mod_cast Fintype.card_pos
    field_simp

open WangBakhitovCoey.Seq in
/-- **Witness for Theorem 2 (i).** At `Seq`, [`Var μ̂ ≤ K² · 2³ · 1/n_a`](goal), with
`K = 1/((1/2)²(1/2))`. -/
theorem var_muHat_le_seq (n : ℕ) :
    (P n).Var
        (muHat (P n) (1 / 2) (E n) (w n) (u n) (cAnchor (G n))
          (yLin (E n) (w n) (fun _ => 0) (fun _ => 1)))
      ≤ Kc (1 / 2) 1 1 1 ^ 2 * ((2 : ℕ) ^ 3 * ((1 : ℕ) : ℝ)) / Fintype.card (Au n) :=
  var_muHat_le hyp 2 1 (fun a => (card_Rset a).le) (fun r => by rw [Aset_eq]; simp)

open WangBakhitovCoey.Seq in
/-- **Witness for Theorem 2 (ii).** Every hypothesis of `eventually_kolmogorov_dist_muHat_le` holds
along `Seq.exp` (`d_𝒜 = 2`, `d_𝓡 = 1`, `n_a Var μ̂ = 21/2`, `2¹⁰/n_a → 0`), so [the Kolmogorov
distance of the standardized estimator to `N(0, 1)` tends to zero](goal). -/
theorem eventually_kolmogorov_dist_muHat_le_seq :
    ∀ ε > 0, ∀ᶠ t in atTop, ∀ s,
      |(bern (1 / 2 : ℝ) (hyp (n := t)).p0.le (hyp (n := t)).p1.le).Pr (fun z =>
        (muHat (bern (1 / 2 : ℝ) (hyp (n := t)).p0.le (hyp (n := t)).p1.le) (1 / 2) (exp t).E
          (exp t).w (exp t).u (cAnchor (exp t).G) (yLin (exp t).E (exp t).w (exp t).α (exp t).β) z
          - tte (yLin (exp t).E (exp t).w (exp t).α (exp t).β))
          / Real.sqrt ((bern (1 / 2 : ℝ) (hyp (n := t)).p0.le (hyp (n := t)).p1.le).Var
            (muHat (bern (1 / 2 : ℝ) (hyp (n := t)).p0.le (hyp (n := t)).p1.le) (1 / 2)
              (exp t).E (exp t).w (exp t).u (cAnchor (exp t).G)
              (yLin (exp t).E (exp t).w (exp t).α (exp t).β))) ≤ s) - stdNormalCDF s| ≤ ε := by
  refine eventually_kolmogorov_dist_muHat_le exp (p := 1 / 2) (Wl := 1) (Wh := 1) (M := 1)
    (c := 21 / 2)
    (fun t => hyp (n := t)) (fun _ => 2) (fun _ => 1) (fun t a => (card_Rset a).le)
    (fun t r => (card_Aset (n := t) r).le)
    (fun _ => ⟨by norm_num, le_rfl⟩) (by norm_num) (fun t => (nvar (n := t)).ge) ?_
  have : Tendsto (fun t : ℕ => (2 ^ 10 : ℝ) * (1 / ((t : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (2 ^ 10 : ℝ)
  refine this.congr fun t => ?_
  change _ = ((2 : ℕ) : ℝ) ^ 10 * ((1 : ℕ) : ℝ) ^ 4 / (Fintype.card (Fin (t + 1)) : ℝ)
  simp [Fintype.card_fin]; ring

/-! ### Corollary 1 -/

namespace Uni

/-- Two units, every edge always present (including self-loops). -/
def E : Fin 2 → Fin 2 → (Fin 2 → Bool) → Bool := fun _ _ _ => true
/-- The anchor graph: the two cross edges. -/
def G : Fin 2 → Fin 2 → Bool := fun a r => decide (a ≠ r)
/-- `w = u = 𝟙[a ≠ r]`. -/
def w : Fin 2 → Fin 2 → ℝ := fun a r => if a = r then 0 else 1

end Uni

open Uni in
/-- **Witness for Corollary 1.** [Every hypothesis of `E_muHatUni_eq_tte` holds on a two-unit
unipartite graph](goal) (`w_aa = u_aa = 0`, `∑_r w_ar u_ar = 1`), so `E μ̂_uni = μ`. -/
theorem E_muHatUni_eq_tte_uni (α β γ : Fin 2 → ℝ) :
    (bern (1 / 2 : ℝ) (by norm_num) (by norm_num)).E
        (muHatUni (bern (1 / 2 : ℝ) (by norm_num) (by norm_num)) (1 / 2) E w w (cAnchor G)
          (yUni E w α β γ))
      = tte (yUni E w α β γ) :=
  E_muHatUni_eq_tte (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (by norm_num) (by norm_num) w w
    (fun a r h => by simp only [G, decide_eq_true_eq]; intro har; exact h (by simp [w, har]))
    (fun a => by fin_cases a <;> simp [w, Fin.sum_univ_two])
    (fun a => by simp [w]) (fun a => by simp [w]) α β γ

end WangBakhitovCoey
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.WangBakhitovCoey

@[deprecated (since := "2026-12-13")] alias witness_theorem1 := E_muHat_eq_tte_seq
@[deprecated (since := "2026-12-13")] alias witness_theorem2_var := var_muHat_le_seq
@[deprecated (since := "2026-12-13")]
alias witness_theorem2_clt := eventually_kolmogorov_dist_muHat_le_seq
@[deprecated (since := "2026-12-13")] alias witness_corollary1 := E_muHatUni_eq_tte_uni

end ExperimentLib.WangBakhitovCoey
