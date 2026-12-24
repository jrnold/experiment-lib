/-
Park & Wager (arXiv:2604.24017v2), §5.2–5.3: Lemma 12, Corollary 13 and Proposition 15 for
independent entries in arbitrary measurable spaces, `W ∼ Measure.pi μ`. The bias bounds are the
abstract ones of `Projections.lean` on bounded measurable functions; the variance bound uses
Efron–Stein over single coordinates and the pointwise steps `vHat_diff_sq_le` and
`sum_xi_sq_le` of `BiasVariance.lean`, which do not involve the design.

* `heteroM`: `H_P`; `heteroM_eq`: its two forms.
* `bias_var_delete_bias_meas` (Lemma 12, bias, with `(νᵢ − 1)⁺`), `bias_var_delete_bias_paper_meas`
  (as printed, under `Nᵢ ≠ ∅`), `bias_var_delete_var_meas` (Lemma 12, variance).
* `bounded_deg_bv_meas` (Corollary 13).
* `oracleUBM`, `oracle_bias_trunc_meas`, `oracle_bias_meas` (Proposition 15).
-/
module

public import ExperimentLib.Papers.NeymanJackknife.General

@[expose] public section

open scoped BigOperators
open Finset MeasureTheory ProbabilityTheory

namespace ExperimentLib
namespace NeymanJackknife

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
  {U : Type*} [Fintype U] [DecidableEq U] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-! ### Local statistics -/

lemma isLocal_of_dependsOn {N : Finset ι} {f : BdFun X} (hf : DependsOn N f.1) :
    (projFam μ).IsLocal N f := fun A hA => Subtype.ext <| by
  refine intOutM_of_depOutside μ A f.1 fun w w' hw => ?_
  exact (dependsOn_iff _ _).mp hf w w' fun i hi => hw i (Finset.disjoint_right.mp hA hi)

/-- [`E[f | W_{−A}] = f`](goal) if [`f` depends only on `W_N`](hyp:hf) and [`A` misses
`N`](hyp:hA). -/
lemma intOutM_of_dependsOn {N A : Finset ι} {f : (∀ i, X i) → ℝ} (hf : DependsOn N f)
    (hA : Disjoint A N) : intOutM μ A f = f :=
  intOutM_of_depOutside μ A f fun w w' hw =>
    (dependsOn_iff _ _).mp hf w w' fun i hi => hw i (Finset.disjoint_right.mp hA hi)

omit [Fintype ι] [DecidableEq ι] [∀ i, IsProbabilityMeasure (μ i)] in
/-- [`Var f ≤ C²`](goal) for [measurable `f`](hyp:hm) with [`|f| ≤ C`](hyp:hC). -/
lemma variance_le_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hm : Measurable f) {C : ℝ} (hC : ∀ w, |f w| ≤ C) : Var[f; P] ≤ C ^ 2 := by
  have hb : Bd f := ⟨hm, C, hC⟩
  rw [variance_eq_sub (hb.memLp P 2)]
  have h : ∫ w, (f ^ 2) w ∂P ≤ ∫ _w, C ^ 2 ∂P := by
    refine integral_mono (hb.sq.integrable P) (integrable_const _) fun w => ?_
    exact sq_le_sq' (abs_le.mp (hC w)).1 (abs_le.mp (hC w)).2
  rw [integral_const, probReal_univ, one_smul] at h
  linarith [sq_nonneg (∫ w, f w ∂P)]

omit [Fintype ι] [DecidableEq ι] [Fintype U] [DecidableEq U] in
/-- [A linear combination of bounded functions](goal), read pointwise. -/
lemma coe_sum_smul (s : Finset U) (c : U → ℝ) (x : U → BdFun X) :
    (∑ i ∈ s, c i • x i : BdFun X).1 = fun w => ∑ i ∈ s, c i * (x i).1 w := by
  funext w
  rw [Submodule.coe_sum, Finset.sum_apply]
  rfl

/-- [The heterogeneity term `H_P = ∑ₖ (τ̄_{−k} − τ)²`](goal) of Lemma 12, `τᵢ = E ψᵢ`. -/
noncomputable def heteroM (N : U → Finset ι) (pt : ι → κ) (ψ : U → (∀ i, X i) → ℝ) : ℝ :=
  heteroVec N pt fun i => ∫ w, ψ i w ∂Measure.pi μ

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- **Lemma 12, the two forms of `H_P`.** [`∑ₖ (τ̄_{−k} − τ)² = n⁻² ∑ₖ (∑_{i ∈ D_k} (τᵢ −
τ̄_{−k}))²`](goal). -/
theorem heteroM_eq (N : U → Finset ι) (pt : ι → κ) (ψ : U → (∀ i, X i) → ℝ) :
    heteroM μ N pt ψ
      = (1 / (Fintype.card U : ℝ) ^ 2)
        * ∑ k, (∑ i ∈ halo N (part pt k), (∫ w, ψ i w ∂Measure.pi μ
          - (1 / ((Fintype.card U : ℝ) - (halo N (part pt k)).card))
            * ∑ i ∈ (halo N (part pt k))ᶜ, ∫ w, ψ i w ∂Measure.pi μ)) ^ 2 :=
  heteroVec_eq N pt _

section Setting

variable (N : U → Finset ι) (pt : ι → κ) (ψ : U → (∀ i, X i) → ℝ) (hm : ∀ i, Measurable (ψ i))
  (hψ : ∀ i, DependsOn (N i) (ψ i)) (C : ℝ) (hC : ∀ i w, |ψ i w| ≤ C)

include hm hC

omit [Fintype ι] [DecidableEq ι] [DecidableEq U] in
lemma bd_tauHat : Bd (tauHat ψ) :=
  (Bd.sum _ fun i _ => ⟨hm i, C, hC i⟩).const_mul _

omit [Fintype ι] in
lemma bd_dropProxy (A : Finset ι) : Bd (dropProxy N ψ A) :=
  (Bd.sum _ fun i _ => ⟨hm i, C, hC i⟩).const_mul _

lemma bd_vHatParts : Bd (vHatParts N pt ψ) :=
  Bd.sum _ fun _ _ => ((bd_tauHat ψ hm C hC).sub (bd_dropProxy N ψ hm C hC _)).sq

/-- The three terms of Lemma 12's bias in the notation of `ProjFamily.bias_bounds`. -/
lemma projFam_terms :
    let x : U → BdFun X := fun i => ⟨ψ i, hm i, C, hC i⟩
    ∑ k, (projFam μ).nsq (∑ i, coef N pt k i • x i) = ∫ w, vHatParts N pt ψ w ∂Measure.pi μ
    ∧ (projFam μ).var (∑ i, (1 / (Fintype.card U : ℝ)) • x i) = Var[tauHat ψ; Measure.pi μ]
    ∧ ∑ k, (projFam μ).nsq ((projFam μ).P Finset.univ (∑ i, coef N pt k i • x i))
      = heteroM μ N pt ψ := by
  intro x
  have hb : ∀ i, Bd (ψ i) := fun i => ⟨hm i, C, hC i⟩
  have hz : ∀ k, (∑ i, coef N pt k i • x i : BdFun X).1
      = fun w => tauHat ψ w - dropProxy N ψ (part pt k) w := fun k => by
    rw [coe_sum_smul]; funext w; exact (zPart_eq N pt ψ k w).symm
  refine ⟨?_, ?_, ?_⟩
  · simp only [projFam_nsq, hz]
    unfold vHatParts
    rw [integral_finsetSum _ fun k _ =>
      ((bd_tauHat ψ hm C hC).sub (bd_dropProxy N ψ hm C hC _)).sq.integrable _]
  · rw [projFam_var, coe_sum_smul]
    congr 1
    funext w
    rw [tauHat, Finset.mul_sum]
  · unfold heteroM heteroVec
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : ((projFam μ).P Finset.univ (∑ i, coef N pt k i • x i)).1
        = fun _ => ∑ i, coef N pt k i * ∫ w, ψ i w ∂Measure.pi μ := by
      funext w
      rw [projFam_P, intOutM_univ, coe_sum_smul,
        integral_finsetSum _ fun i _ => ((hb i).const_mul _).integrable _]
      exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    rw [projFam_nsq, h1]
    have h2 := zPart_eq N pt (fun i (_ : ι → Unit) => ∫ w, ψ i w ∂Measure.pi μ) k fun _ => ()
    rw [← h2]
    simp only [tauHat, dropProxy, integral_const, probReal_univ, one_smul]
    ring

include hψ

/-- **Lemma 12 (bias_var_delete), bias.** Let [`W` have independent entries in arbitrary measurable
spaces](hyp:μ). If [each `ψᵢ` is measurable](hyp:hm), [depends only on `W_{Nᵢ}`](hyp:hψ) and
satisfies [`|ψᵢ| ≤ C`](hyp:hC), then [`0 ≤ E V̂ − Var τ̂ − H_P ≤ (C² h_⋆/n²)(∑ᵢ (νᵢ − 1)⁺ + ∑ₖ
|D_k|²/(n − |D_k|))`](goal). -/
theorem bias_var_delete_bias_meas :
    0 ≤ ∫ w, vHatParts N pt ψ w ∂Measure.pi μ - Var[tauHat ψ; Measure.pi μ] - heteroM μ N pt ψ
    ∧ ∫ w, vHatParts N pt ψ w ∂Measure.pi μ - Var[tauHat ψ; Measure.pi μ] - heteroM μ N pt ψ
      ≤ C ^ 2 * hStar N / (Fintype.card U : ℝ) ^ 2 * (∑ i, ((nu N pt i - 1 : ℕ) : ℝ)
        + ∑ k, ((halo N (part pt k)).card : ℝ) ^ 2
            / ((Fintype.card U : ℝ) - (halo N (part pt k)).card)) := by
  obtain ⟨h1, h2, h3⟩ := projFam_terms μ N pt ψ hm C hC
  rw [← h1, ← h2, ← h3]
  refine (projFam μ).bias_bounds N pt _ (fun i => isLocal_of_dependsOn μ (hψ i)) C fun i => ?_
  rw [projFam_var]
  exact variance_le_sq _ (hm i) (hC i)

/-- **Lemma 12 (bias_var_delete), bias, as printed**: `bias_var_delete_bias_meas` when [every
`Nᵢ` is nonempty](hyp:hN), where [`(νᵢ − 1)⁺ = νᵢ − 1`](goal). The paper does not state `Nᵢ ≠ ∅`;
its IPW estimator satisfies it (`IPWM.N_nonempty`). -/
theorem bias_var_delete_bias_paper_meas (hN : ∀ i, (N i).Nonempty) :
    0 ≤ ∫ w, vHatParts N pt ψ w ∂Measure.pi μ - Var[tauHat ψ; Measure.pi μ] - heteroM μ N pt ψ
    ∧ ∫ w, vHatParts N pt ψ w ∂Measure.pi μ - Var[tauHat ψ; Measure.pi μ] - heteroM μ N pt ψ
      ≤ C ^ 2 * hStar N / (Fintype.card U : ℝ) ^ 2 * (∑ i, ((nu N pt i : ℝ) - 1)
        + ∑ k, ((halo N (part pt k)).card : ℝ) ^ 2
            / ((Fintype.card U : ℝ) - (halo N (part pt k)).card)) := by
  have h := bias_var_delete_bias_meas μ N pt ψ hm hψ C hC
  have hc : ∀ i, ((nu N pt i - 1 : ℕ) : ℝ) = (nu N pt i : ℝ) - 1 := fun i => by
    rw [Nat.cast_sub (one_le_nu N pt i (hN i)), Nat.cast_one]
  simp only [hc] at h
  exact h

end Setting

/-! ### Lemma 12: the variance -/

/-- **Efron–Stein, one block.** If [`(f(w) − f(w^{(A)}))² ≤ h(w) + h(w^{(A)})`](hyp:hfh), `w^{(A)}`
redrawing the coordinates in [`A`](hyp:A), then [`E(f − E[f | W_{−A}])² ≤ E h`](goal). -/
lemma integral_resid_sq_le {f h : (∀ i, X i) → ℝ} (hf : Bd f) (hh : Bd h) (A : Finset ι)
    (hfh : ∀ w v, (f w - f (mergeOn A v w)) ^ 2 ≤ h w + h (mergeOn A v w)) :
    ∫ w, (f w - intOutM μ A f w) ^ 2 ∂Measure.pi μ ≤ ∫ w, h w ∂Measure.pi μ := by
  set P := Measure.pi μ
  set g := intOutM μ A f
  have hg : Bd g := hf.intOutM μ A
  -- the inner integral of both sides
  have hin : ∀ w, f w ^ 2 + -2 * f w * g w + intOutM μ A (fun u => f u ^ 2) w
      ≤ h w + intOutM μ A h w := by
    intro w
    have hfm := bd_mergeOn hf A w
    have e1 : ∫ v, (f w - f (mergeOn A v w)) ^ 2 ∂P
        = f w ^ 2 + -2 * f w * g w + intOutM μ A (fun u => f u ^ 2) w := by
      have : ∀ v, (f w - f (mergeOn A v w)) ^ 2
          = (f w ^ 2 + -2 * f w * f (mergeOn A v w)) + f (mergeOn A v w) ^ 2 := fun v => by ring
      simp only [this]
      rw [integral_add (((Bd.const _).add (hfm.const_mul _)).integrable _) (hfm.sq.integrable _),
        integral_add ((Bd.const _).integrable _) ((hfm.const_mul _).integrable _),
        integral_const_mul]
      simp [P, g, intOutM]
    have e2 : ∫ v, (h w + h (mergeOn A v w)) ∂P = h w + intOutM μ A h w := by
      rw [integral_add ((Bd.const _).integrable _) ((bd_mergeOn hh A w).integrable _)]
      simp [P, intOutM]
    rw [← e1, ← e2]
    exact integral_mono (((Bd.const _).sub hfm).sq.integrable _)
      (((Bd.const _).add (bd_mergeOn hh A w)).integrable _) (hfh w)
  have hfg : Bd (fun w => f w * g w) := hf.mul hg
  have i1 : ∫ w, intOutM μ A (fun u => f u ^ 2) w ∂P = ∫ w, f w ^ 2 ∂P := integral_merge μ hf.sq A
  have i2 : ∫ w, intOutM μ A h w ∂P = ∫ w, h w ∂P := integral_merge μ hh A
  have i3 : ∫ w, g w * g w ∂P = ∫ w, f w * g w ∂P := by
    have := integral_intOutM_mul μ hf hg A
    rwa [intOutM_of_depOutside μ A g (depOutside_intOutM μ A f)] at this
  have hout := integral_mono (μ := P)
    (((hf.sq.add (hfg.const_mul (-2))).add (hf.sq.intOutM μ A)).integrable _)
    ((hh.add (hh.intOutM μ A)).integrable _) (fun w => by
      have := hin w
      simp only at this ⊢
      linarith)
  rw [integral_add ((hf.sq.add (hfg.const_mul (-2))).integrable _)
      ((hf.sq.intOutM μ A).integrable _),
    integral_add (hf.sq.integrable _) ((hfg.const_mul (-2)).integrable _), integral_const_mul,
    integral_add (hh.integrable _) ((hh.intOutM μ A).integrable _), i1, i2] at hout
  have hl : ∫ w, (f w - g w) ^ 2 ∂P
      = ∫ w, f w ^ 2 ∂P + -2 * ∫ w, f w * g w ∂P + ∫ w, g w * g w ∂P := by
    have : ∀ w, (f w - g w) ^ 2 = (f w ^ 2 + -2 * (f w * g w)) + g w * g w := fun w => by ring
    simp only [this]
    rw [integral_add ((hf.sq.add (hfg.const_mul (-2))).integrable _) ((hg.mul hg).integrable _),
      integral_add (hf.sq.integrable _) ((hfg.const_mul (-2)).integrable _), integral_const_mul]
  rw [hl, i3]
  linarith

/-- **Efron–Stein over single coordinates**: [`Var f ≤ ∑_j E(f − E[f | W_{−j}])²`](goal) for
[bounded measurable `f`](hyp:hf). -/
lemma efronStein_meas {f : (∀ i, X i) → ℝ} (hf : Bd f) :
    Var[f; Measure.pi μ] ≤ ∑ j, ∫ w, (f w - intOutM μ {j} f w) ^ 2 ∂Measure.pi μ := by
  have h := (projFam μ).var_le_oracle (id : ι → ι) ⟨f, hf⟩
  rw [projFam_var] at h
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  have : part id j = {j} := by ext i; simp [part]
  rw [projFam_nsq, this]
  rfl

/-- **Lemma 12 (bias_var_delete), variance.** Let [`W` have independent entries in arbitrary
measurable spaces](hyp:μ). If [each `ψᵢ` is measurable](hyp:hm), [depends only on
`W_{Nᵢ}`](hyp:hψ), [`|ψᵢ| ≤ C`](hyp:hC) and [`|D_k| < n` for every part](hyp:hd), then [`Var V̂ ≤
8 C² h_⋆ · N_⋆ ν_⋆ d_⋆/(n − d_⋆)² · E V̂`](goal). The hypothesis `|D_k| < n` is implicit in the
paper, whose proxy divides by `n − |D_k|`. -/
theorem bias_var_delete_var_meas (N : U → Finset ι) (pt : ι → κ) (ψ : U → (∀ i, X i) → ℝ)
    (hm : ∀ i, Measurable (ψ i)) (hψ : ∀ i, DependsOn (N i) (ψ i)) (C : ℝ)
    (hC : ∀ i w, |ψ i w| ≤ C) (hd : ∀ k, (halo N (part pt k)).card < Fintype.card U) :
    Var[vHatParts N pt ψ; Measure.pi μ]
      ≤ 8 * C ^ 2 * hStar N * ((NStar N : ℝ) * nuStar N pt * dStar N pt
          / ((Fintype.card U : ℝ) - dStar N pt) ^ 2) * ∫ w, vHatParts N pt ψ w ∂Measure.pi μ := by
  set P := Measure.pi μ
  set c := 8 * C ^ 2 * (hStar N : ℝ)
  have hc : 0 ≤ c := by positivity
  have hV := bd_vHatParts N pt ψ hm C hC
  have hx : ∀ i, Bd (fun w => xi N pt ψ i w ^ 2) := fun i =>
    (Bd.sum _ fun k _ =>
      ((bd_tauHat ψ hm C hC).sub (bd_dropProxy N ψ hm C hC _)).const_mul _).sq
  have he : ∀ i, 0 ≤ ∫ w, xi N pt ψ i w ^ 2 ∂P := fun i => integral_nonneg fun _ => sq_nonneg _
  have hj : ∀ j, ∫ w, (vHatParts N pt ψ w - intOutM μ {j} (vHatParts N pt ψ) w) ^ 2 ∂P
      ≤ c * ∑ i ∈ halo N {j}, ∫ w, xi N pt ψ i w ^ 2 ∂P := by
    intro j
    have h := integral_resid_sq_le μ hV ((Bd.sum (halo N {j}) fun i _ => hx i).const_mul c) {j}
      fun w v => by
        refine (vHat_diff_sq_le N pt ψ hψ C hC j w (mergeOn {j} v w) fun l hl =>
          (mergeOn_eq_outside {j} v w l (Finset.notMem_singleton.mpr hl)).symm).trans
          (le_of_eq ?_)
        rw [Finset.sum_add_distrib, mul_add]
    rwa [integral_const_mul, integral_finsetSum _ fun i _ => (hx i).integrable _] at h
  have hswap : ∑ j, ∑ i ∈ halo N {j}, ∫ w, xi N pt ψ i w ^ 2 ∂P
      = ∑ i, ((N i).card : ℝ) * ∫ w, xi N pt ψ i w ^ 2 ∂P := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun i => N i) (fun j i => by
      simp [mem_halo_iff, Finset.disjoint_singleton_right])]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_const, nsmul_eq_mul]
  have hNi : ∀ i, ((N i).card : ℝ) ≤ NStar N := fun i => by
    exact_mod_cast Finset.le_sup (f := fun i : U => (N i).card) (Finset.mem_univ i)
  calc Var[vHatParts N pt ψ; P]
      ≤ ∑ j, ∫ w, (vHatParts N pt ψ w - intOutM μ {j} (vHatParts N pt ψ) w) ^ 2 ∂P :=
        efronStein_meas μ hV
    _ ≤ ∑ j, c * ∑ i ∈ halo N {j}, ∫ w, xi N pt ψ i w ^ 2 ∂P :=
        Finset.sum_le_sum fun j _ => hj j
    _ = c * ∑ i, ((N i).card : ℝ) * ∫ w, xi N pt ψ i w ^ 2 ∂P := by
        rw [← Finset.mul_sum, hswap]
    _ ≤ c * ∑ i, (NStar N : ℝ) * ∫ w, xi N pt ψ i w ^ 2 ∂P :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (hNi i) (he i)) hc
    _ = c * NStar N * ∫ w, ∑ i, xi N pt ψ i w ^ 2 ∂P := by
        rw [← Finset.mul_sum, integral_finsetSum _ fun i _ => (hx i).integrable _]; ring
    _ ≤ c * NStar N * ∫ w, (nuStar N pt : ℝ) * dStar N pt
          / ((Fintype.card U : ℝ) - dStar N pt) ^ 2 * vHatParts N pt ψ w ∂P :=
        mul_le_mul_of_nonneg_left (integral_mono ((Bd.sum _ fun i _ => hx i).integrable _)
          ((hV.const_mul _).integrable _) fun w => sum_xi_sq_le N pt ψ hd w) (by positivity)
    _ = _ := by
        rw [integral_const_mul]
        ring

/-- **Corollary 13 (bounded_deg_bv), explicit constants.** Let [`W` have independent entries in
arbitrary measurable spaces](hyp:μ). If [each `ψᵢ` is measurable](hyp:hm), [depends only on
`W_{Nᵢ}`](hyp:hψ), [`|ψᵢ| ≤ C`](hyp:hC), [`N_⋆ ≤ b`](hyp:hN), [`h_⋆ ≤ b`](hyp:hh), [`d_⋆ ≤
c₁ n/K`](hyp:hd) and [`n − d_⋆ ≥ c₂ n` with `c₂ > 0`](hyp:hnd), then [`0 ≤ E V̂ − Var τ̂ − H_P ≤
C² b² |∂_P|/n² + (C² b c₁²/c₂)/(nK)` and `Var V̂ ≤ (8 C² b³ c₁/c₂²) E V̂/(nK)`](goal). -/
theorem bounded_deg_bv_meas [Nonempty U] (N : U → Finset ι) (pt : ι → κ)
    (ψ : U → (∀ i, X i) → ℝ) (hm : ∀ i, Measurable (ψ i)) (hψ : ∀ i, DependsOn (N i) (ψ i))
    (C : ℝ) (hC : ∀ i w, |ψ i w| ≤ C) (b c₁ c₂ : ℝ) (hc₂ : 0 < c₂) (hN : (NStar N : ℝ) ≤ b)
    (hh : (hStar N : ℝ) ≤ b)
    (hd : (dStar N pt : ℝ) ≤ c₁ * Fintype.card U / Fintype.card κ)
    (hnd : c₂ * Fintype.card U ≤ (Fintype.card U : ℝ) - dStar N pt) :
    0 ≤ ∫ w, vHatParts N pt ψ w ∂Measure.pi μ - Var[tauHat ψ; Measure.pi μ] - heteroM μ N pt ψ
    ∧ ∫ w, vHatParts N pt ψ w ∂Measure.pi μ - Var[tauHat ψ; Measure.pi μ] - heteroM μ N pt ψ
      ≤ C ^ 2 * b ^ 2 * (boundary N pt).card / (Fintype.card U : ℝ) ^ 2
        + C ^ 2 * b * c₁ ^ 2 / c₂ / ((Fintype.card U : ℝ) * Fintype.card κ)
    ∧ Var[vHatParts N pt ψ; Measure.pi μ]
      ≤ 8 * C ^ 2 * b ^ 3 * c₁ / c₂ ^ 2 * (∫ w, vHatParts N pt ψ w ∂Measure.pi μ)
          / ((Fintype.card U : ℝ) * Fintype.card κ) := by
  obtain ⟨hlo, hup⟩ := bias_var_delete_bias_meas μ N pt ψ hm hψ C hC
  exact ⟨hlo, bounded_deg_arith N pt C (integral_nonneg fun w =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _) hup (bias_var_delete_var_meas μ N pt ψ hm hψ C hC)
    b c₁ c₂ hc₂ hN hh hd hnd⟩

/-! ### Proposition 15 -/

/-- [The oracle upper bound](goal) `UB = ∑ₖ E(f − E[f | W_{−V_k}])²` for [a partition](hyp:pt)
and [a statistic](hyp:f). -/
noncomputable def oracleUBM (pt : ι → κ) (f : (∀ i, X i) → ℝ) : ℝ :=
  ∑ k, ∫ w, (f w - intOutM μ (part pt k) f w) ^ 2 ∂Measure.pi μ

omit [DecidableEq U] in
/-- **Proposition 15, general local statistics.** Let [`W` have independent entries in arbitrary
measurable spaces](hyp:μ). For [measurable](hyp:hm) [`ψᵢ` depending on `W_{Nᵢ}`](hyp:hψ) with
[`|ψᵢ| ≤ C`](hyp:hC), [`0 ≤ UB − Var τ̂ ≤ (C² h_⋆/n²) ∑ᵢ (νᵢ − 1)⁺`](goal). -/
theorem oracle_bias_trunc_meas (N : U → Finset ι) (pt : ι → κ) (ψ : U → (∀ i, X i) → ℝ)
    (hm : ∀ i, Measurable (ψ i)) (hψ : ∀ i, DependsOn (N i) (ψ i)) (C : ℝ)
    (hC : ∀ i w, |ψ i w| ≤ C) :
    0 ≤ oracleUBM μ pt (tauHat ψ) - Var[tauHat ψ; Measure.pi μ] ∧
      oracleUBM μ pt (tauHat ψ) - Var[tauHat ψ; Measure.pi μ]
        ≤ C ^ 2 * hStar N / (Fintype.card U : ℝ) ^ 2 * ∑ i, ((nu N pt i - 1 : ℕ) : ℝ) := by
  set x : U → BdFun X := fun i => ⟨ψ i, hm i, C, hC i⟩
  classical
  have hT : (⟨tauHat ψ, bd_tauHat ψ hm C hC⟩ : BdFun X)
      = ∑ i, (1 / (Fintype.card U : ℝ)) • x i := Subtype.ext <| by
    rw [coe_sum_smul]; funext w; exact Finset.mul_sum _ _ _
  have h := (projFam μ).oracle_bounds N pt x (fun i => isLocal_of_dependsOn μ (hψ i)) C
    (fun i => by rw [projFam_var]; exact variance_le_sq _ (hm i) (hC i)) _ hT
  simp only [projFam_var, projFam_nsq] at h
  exact h

omit [DecidableEq U] in
/-- **Proposition 15 (oracle_bias_prop), general local statistics, printed bound.** As
`oracle_bias_trunc_meas`, with [every `Nᵢ ≠ ∅`](hyp:hN): [`0 ≤ UB − Var τ̂ ≤ (C² h_⋆/n²) ∑ᵢ (νᵢ −
1)`](goal). The IPW setting supplies `Nᵢ ≠ ∅` (`IPWM.N_nonempty`). -/
theorem oracle_bias_meas (N : U → Finset ι) (pt : ι → κ) (ψ : U → (∀ i, X i) → ℝ)
    (hm : ∀ i, Measurable (ψ i)) (hψ : ∀ i, DependsOn (N i) (ψ i))
    (hN : ∀ i, (N i).Nonempty) (C : ℝ) (hC : ∀ i w, |ψ i w| ≤ C) :
    0 ≤ oracleUBM μ pt (tauHat ψ) - Var[tauHat ψ; Measure.pi μ] ∧
      oracleUBM μ pt (tauHat ψ) - Var[tauHat ψ; Measure.pi μ]
        ≤ C ^ 2 * hStar N / (Fintype.card U : ℝ) ^ 2 * ∑ i, ((nu N pt i : ℝ) - 1) := by
  obtain ⟨h0, h1⟩ := oracle_bias_trunc_meas μ N pt ψ hm hψ C hC
  refine ⟨h0, h1.trans (le_of_eq ?_)⟩
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_sub (one_le_nu_cov N pt (hN i)), Nat.cast_one]

end NeymanJackknife
end ExperimentLib
