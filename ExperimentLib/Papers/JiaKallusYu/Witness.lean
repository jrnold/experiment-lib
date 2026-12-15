/-
Jia, Kallus & Yu (arXiv:2312.15574v6): the minimum-exposure form of the corrected Theorem 3.1,
and non-vacuity witnesses.

* `Setup.vt_le_pmin`: `v_{it} = 1/p_{it1} + 1/p_{it0} ≤ q^{−k_i} + (1 − q)^{−k_i}` with
  `k_i = d_Π(i)(1 + ⌈r/ℓ⌉)`, from `expProb_ge`; for the fair design this is `2 · 2^{k_i}`, the
  paper's `2/p_i^min`.
* `Model.mse_le_pmin`: `mse_le` with `V_i` from `vt_le_pmin`.
* Witness (`W.S`, `W.M`): two units in one cluster, each in the other's neighbourhood, `T = 4`,
  `ℓ = 2`, the fair design, and the full model (`FullModel.lean`) of the copy chain with
  `ρ = 1/2` started in state 0, with random states and independent noise `±1/2` (`σ² = 1/4`).
  `W.hyps` derives every hypothesis of `mse_le` (`MeanBounded`, `Causal`, `Mixing`, `CondCov`,
  `SecondMoment (1 + σ²)`, `0 ≤ ρ < 1`) from the model: `Mixing` by Lemma 6.1, `CondCov` from
  rapid mixing and independence across units (`Markov.full_condCov`). `W.cc_ne_zero`: the
  conditional covariances are not trivial (`1/8`). `W.dep`: the units are adjacent in the
  dependence graph. `W.gate_ge`: the effect is not trivial (`Δ ≥ 1/2`). `W.mse` and `W.bias`
  apply the main theorems.
-/
module

public import ExperimentLib.Papers.JiaKallusYu.Counterexamples

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib
open ExperimentLib.Statistics.DesignBased (uniformDesign E_uniformDesign)

set_option linter.unusedSectionVars false

namespace JiaKallusYu

variable {U K : Type*} [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K]

namespace Setup

variable (S : Setup U K)

/-- The [exponent `k_i = d_Π(i)(1 + ⌈r/ℓ⌉)`](goal) of the minimum exposure probability. -/
def kmin (r : ℕ) (i : U) : ℕ := S.cdeg i * ((r + S.ℓ - 1) / S.ℓ + 1)

/-- [`v_{it} ≤ q^{−k_i} + (1 − q)^{−k_i}`](goal). -/
theorem vt_le_pmin (r : ℕ) (i : U) (t : Fin S.T) :
    S.vt r i t ≤ 1 / S.prob true ^ S.kmin r i + 1 / S.prob false ^ S.kmin r i := by
  unfold vt kmin
  have h : ∀ a, 1 / S.expProb r a i t ≤ 1 / S.prob a ^ (S.cdeg i * ((r + S.ℓ - 1) / S.ℓ + 1)) :=
    fun a => one_div_le_one_div_of_le (pow_pos (S.prob_pos a) _) (S.expProb_ge r a i t)
  linarith [h true, h false]

end Setup

namespace Model

variable {S : Setup U K} {Ω : Type*} [Fintype Ω] (M : Model S Ω)

/-- **Theorem 3.1, corrected, minimum-exposure form.** Under the model hypotheses with
[`0 ≤ ρ < 1`](hyp:hρ0,hρ1), [`MSE(Δ̂^r) ≤ 4ρ^{2r} + ((2(r+ℓ)+1)/T) M₂ N^{−2} Σ_{i≁i'} √(V_i V_{i'})
+ 24ρ^{r+1}/((1 − ρ)T) · N^{−2} |{i ≁ i'}|`](goal) with `V_i = q^{−k_i} + (1 − q)^{−k_i}`. -/
theorem mse_le_pmin {ρ M2 : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hB : M.MeanBounded)
    (hC : M.Causal) (hmix : M.Mixing ρ) (hcc : M.CondCov ρ) (hM2 : M.SecondMoment M2)
    (hM2' : 0 ≤ M2) (r : ℕ) :
    M.joint.E (fun z => (M.est r z - M.gate) ^ 2)
      ≤ 4 * ρ ^ (2 * r)
        + ((2 * (r + S.ℓ : ℝ) + 1) / S.T * M2 * ((1 / (Fintype.card U : ℝ) ^ 2)
          * ∑ i, ∑ i', (if S.Dep i i' then Real.sqrt
              ((1 / S.prob true ^ S.kmin r i + 1 / S.prob false ^ S.kmin r i)
                * (1 / S.prob true ^ S.kmin r i' + 1 / S.prob false ^ S.kmin r i')) else 0))
        + 24 * (ρ ^ (r + 1) / (1 - ρ)) / S.T * ((1 / (Fintype.card U : ℝ) ^ 2)
          * ∑ i, ∑ i', (if S.Dep i i' then (1 : ℝ) else 0))) :=
  M.mse_le hρ0 hρ1 hB hC hmix hcc hM2 hM2' r _ (S.vt_le_pmin r)

end Model

namespace W

/-- Two units in one cluster, both in each other's neighbourhood, `T = 4`, `ℓ = 2`, fair
design. -/
noncomputable abbrev S : Setup (Fin 2) Unit where
  T := 4
  ℓ := 2
  hℓ := by norm_num
  clus := fun _ => ()
  nb := fun _ => univ
  self_mem := by simp
  q := 1 / 2
  hq0 := by norm_num
  hq1 := by norm_num

/-- The [initial law `δ₀`](goal). -/
def D0 : Fin 2 → Bool → ℝ := fun _ s => if s then 0 else 1

lemma D0_isProb : ∀ i, IsProb (D0 i) := fun _ =>
  ⟨fun s => by unfold D0; split_ifs <;> norm_num, by simp [D0]⟩

/-- The [copy chain with `ρ = 1/2`](goal). -/
noncomputable def Mk : Markov S Bool :=
  copyChain S (1 / 2) (by norm_num) (by norm_num) D0 D0_isProb

/-- The [noise law](goal): `ε_{it} = ±1/2` with probability `1/2` each, independent. -/
noncomputable def ν : Fin 2 × Fin S.T → FiniteDesign Bool := fun _ => uniformDesign Bool

/-- The [noise values](goal). -/
noncomputable def ε : Fin 2 × Fin S.T → Bool → ℝ := fun _ e => if e then 1 / 2 else -1 / 2

lemma hε : ∀ a, (ν a).E (ε a) = 0 := fun _ => by
  simp [ν, ε, E_uniformDesign]; norm_num

lemma hσ : ∀ a, (ν a).E (fun e => ε a e ^ 2) ≤ 1 / 4 := fun _ => by
  simp [ν, ε, E_uniformDesign]; norm_num

/-- The [full model](goal): random copy-chain states plus noise (`FullModel.lean`). -/
noncomputable def M : Model S ((Fin 2 → Path Bool S.T) × (Fin 2 × Fin S.T → Bool)) :=
  Mk.fullModel ν ε

/-- [Every hypothesis of `mse_le` holds](goal) with `ρ = 1/2` and `M₂ = 1 + σ² = 5/4`, each
derived from the model (`Markov.full_*`), none assumed. -/
theorem hyps :
    (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ M.MeanBounded ∧ M.Causal ∧ M.Mixing (1 / 2) ∧
      M.CondCov (1 / 2) ∧ M.SecondMoment (1 + 1 / 4) ∧ (0 : ℝ) ≤ 1 + 1 / 4 :=
  ⟨by norm_num, by norm_num, Mk.full_meanBounded ν ε hε, Mk.full_causal ν ε hε,
    Mk.full_mixing ν ε hε (by norm_num) (CopyChain.contraction S _ _ D0 D0_isProb),
    Mk.full_condCov ν ε hε (by norm_num) (CopyChain.contraction S _ _ D0 D0_isProb),
    Mk.full_secondMoment ν ε hε hσ, by norm_num⟩

/-- [The conditional covariances are not trivial](goal): `Cov(Y_{0,0}, Y_{0,1} | W = 1) =
p₀(1 − p₀)ρ = 1/8`. -/
theorem cc_ne_zero :
    M.cc 0 ⟨0, by norm_num⟩ 0 ⟨1, by norm_num⟩ (fun _ _ => true) = 1 / 8 := by
  unfold M Mk
  rw [CopyChain.full_cc S _ _ D0 D0_isProb ν ε hε 0 (show (0 : ℕ) < 1 by norm_num)]
  have hs := ((copyChain S (1 / 2) (by norm_num) (by norm_num) D0 D0_isProb).law_isProb
    D0_isProb 0 (fun _ _ => true) 0).2
  simp only [Fintype.sum_bool] at hs
  have h1 := CopyChain.law_zero_true S (ρ := 1 / 2) (by norm_num) (by norm_num) D0 D0_isProb 0
    (fun _ _ => true)
  have hcol : Markov.col (S := S) (fun _ _ => true) 0 0 = true := by simp [Markov.col]
  rw [hcol] at h1
  simp only [D0, if_true] at h1
  have hf : (copyChain S (1 / 2) (by norm_num) (by norm_num) D0 D0_isProb).law D0 0
      (fun _ _ => true) 0 false = 1 / 2 := by linarith
  show (if true then (1 : ℝ) else 0) * (if true then 1 else 0)
      * ((copyChain S (1 / 2) _ _ D0 D0_isProb).law D0 0 (fun _ _ => true) 0 true
        * (copyChain S (1 / 2) _ _ D0 D0_isProb).law D0 0 (fun _ _ => true) 0 false)
      * (1 / 2) ^ (1 - 0) = 1 / 8
  rw [hf, h1]
  norm_num

/-- [The two units share a cluster, so they are adjacent in the dependence graph](goal). -/
theorem dep : S.Dep 0 1 := by
  unfold Setup.Dep
  rw [Finset.not_disjoint_iff]
  exact ⟨(), by simp, by simp⟩

/-- [The witness has a non-trivial effect: `Δ ≥ 1/2`](goal). -/
theorem gate_ge : 1 / 2 ≤ M.gate := by
  have hterm : ∀ (i : Fin 2) (t : Fin S.T),
      1 / 2 ≤ M.m i t (fun _ _ => true) - M.m i t (fun _ _ => false) := by
    intro i t
    unfold M
    rw [Mk.full_m ν ε hε, Mk.full_m ν ε hε]
    show 1 / 2 ≤ Mk.mean D0 i t _ - Mk.mean D0 i t _
    unfold Mk
    rw [CopyChain.mean_eq, CopyChain.mean_eq]
    simp only [if_true, one_mul, Bool.false_eq_true, if_false, zero_mul, sub_zero]
    have hcol : ∀ n, n < 4 → Markov.col (S := S) (fun _ _ => true) n i = true := by
      intro n hn; simp [Markov.col, hn]
    have hnn := ((copyChain S (1 / 2) (by norm_num) (by norm_num) D0 D0_isProb).law_isProb
      D0_isProb i (fun _ _ => true))
    rcases Nat.eq_zero_or_pos t.val with h0 | hpos
    · rw [h0, CopyChain.law_zero_true, hcol 0 (by norm_num)]
      simp [D0]; norm_num
    · obtain ⟨n, hn⟩ : ∃ n, t.val = n + 1 := ⟨t.val - 1, by omega⟩
      rw [hn, CopyChain.law_succ_true, hcol (n + 1) (by have : t.val < 4 := t.isLt; omega)]
      have := (hnn n).1 true
      simp only [if_true]
      linarith
  unfold Model.gate
  have hsum : (8 : ℝ) * (1 / 2) ≤ ∑ i : Fin 2, ∑ t : Fin S.T,
      (M.m i t (fun _ _ => true) - M.m i t (fun _ _ => false)) := by
    calc (8 : ℝ) * (1 / 2) = ∑ _i : Fin 2, ∑ _t : Fin S.T, (1 / 2 : ℝ) := by
          simp; norm_num
      _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun t _ => hterm i t
  have h8 : (1 / ((Fintype.card (Fin 2) : ℝ) * (S.T : ℝ))) = 1 / 8 := by
    simp only [Fintype.card_fin]; norm_num
  rw [h8]
  linarith

/-- [The corrected MSE bound applies to the witness](goal). -/
theorem mse (r : ℕ) :
    M.joint.E (fun z => (M.est r z - M.gate) ^ 2)
      ≤ 4 * (1 / 2 : ℝ) ^ (2 * r)
        + ((2 * (r + S.ℓ : ℝ) + 1) / S.T * (1 + 1 / 4)
          * ((1 / (Fintype.card (Fin 2) : ℝ) ^ 2)
          * ∑ i, ∑ i', (if S.Dep i i' then Real.sqrt
              ((1 / S.prob true ^ S.kmin r i + 1 / S.prob false ^ S.kmin r i)
                * (1 / S.prob true ^ S.kmin r i' + 1 / S.prob false ^ S.kmin r i')) else 0))
        + 24 * ((1 / 2 : ℝ) ^ (r + 1) / (1 - 1 / 2)) / S.T
          * ((1 / (Fintype.card (Fin 2) : ℝ) ^ 2)
          * ∑ i, ∑ i', (if S.Dep i i' then (1 : ℝ) else 0))) :=
  M.mse_le_pmin (by norm_num) (by norm_num) hyps.2.2.1 hyps.2.2.2.1 hyps.2.2.2.2.1
    hyps.2.2.2.2.2.1 hyps.2.2.2.2.2.2.1 (by norm_num) r

/-- [The bias bound applies to the witness](goal): `|E Δ̂^r − Δ| ≤ 2 (1/2)^r`. -/
theorem bias (r : ℕ) : |M.joint.E (M.est r) - M.gate| ≤ 2 * (1 / 2) ^ r :=
  M.bias_le (by norm_num) hyps.2.2.2.2.1 r

end W

end JiaKallusYu
