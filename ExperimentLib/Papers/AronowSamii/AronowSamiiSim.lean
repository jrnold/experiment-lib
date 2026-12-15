/-
M16d: Aronow & Samii (2017, arXiv:1305.6156), §4, Proposition 4.1: the HT estimator with
exposure probabilities estimated from `R` simulated replicates of the design.

The paper estimates `πᵢ(d)` by `π̂ᵢ(d) = (Xᵢ + 1)/(R + 1)`, where `Xᵢ` counts the replicates
giving unit `i` exposure `d`, and plugs it into the HT total. We model the experiment's assignment
and the `R` replicates as `R + 1` independent draws from the design (`repDesign`; coordinate `0`
is the experiment). Everything is exact.

* `E_htTotalSim`: `E ŷᵀ_{HT,R}(d) = ∑ᵢ yᵢ(d)[1 − (1 − πᵢ(d))^{R+1}]`, the first display of the
  paper's proof. No positivity is needed. The proof is by exchangeability of the `R + 1` draws
  (`repDesign_E_comp_perm`, `E_first_div_count`), not the binomial moment.
* `E_htTotalSim_sub_eq`: the bias is `−∑ᵢ yᵢ(d)(1 − πᵢ(d))^{R+1}`.
* **Proposition 4.1 is false as stated.** Its last step, `|∑ᵢ yᵢ(1 − πᵢ)^{R+1}| ≤
  |yᵀ|(1 −
  π₀)^{R+1}`, needs the outcomes to share a sign. `htTotalSim_relBias_counterexample`: two units
  with `π = (1/2, 3/4)`, `y = (1, −1/2)` have relative bias `2(1/2)^{R+1} − (1/4)^{R+1}`, above the
  claimed bound `(1/2)^{R+1}` for every `R`.
* Corrected statement, `abs_relBias_htTotalSim_le_of_sameSign`: if all `yᵢ(d)` are `≥ 0` (or all
  `≤ 0`), the relative bias is at most `(1 − π₀(d))^{R+1}`.
-/
module

public import ExperimentLib.Core.Exposure.ExposureMapping
public import Causalean.Stat.FiniteDesign.Product

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {Ω : Type*} [Fintype Ω]

/-! ### Exchangeable replicates -/

/-- [`R + 1` independent draws](goal) from [a design](hyp:D): coordinate `0` is the experiment's
assignment, coordinates `1, …, R` are [the simulation replicates](hyp:R). -/
noncomputable def repDesign (D : FiniteDesign Ω) (R : ℕ) : FiniteDesign (Fin (R + 1) → Ω) :=
  prodDesign fun _ => D

/-- **Exchangeability.** Permuting the coordinates of [iid draws](hyp:D) by [a
permutation](hyp:σ) leaves [every expectation](goal) unchanged. -/
theorem repDesign_E_comp_perm (D : FiniteDesign Ω) (R : ℕ) (σ : Equiv.Perm (Fin (R + 1)))
    (g : (Fin (R + 1) → Ω) → ℝ) :
    (repDesign D R).E (fun w => g (w ∘ σ)) = (repDesign D R).E g := by
  let e : (Fin (R + 1) → Ω) ≃ (Fin (R + 1) → Ω) := Equiv.arrowCongr σ.symm (Equiv.refl Ω)
  have he : ∀ w, e w = w ∘ σ := fun w => by
    funext i; simp [e, Equiv.arrowCongr]
  unfold repDesign FiniteDesign.E
  simp only [prodDesign_p]
  conv_rhs => rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [he]
  congr 1
  exact (Equiv.prod_comp σ fun i => D.p (w i)).symm

/-- The number of the `R + 1` draws that fall in [an event](hyp:A) ([the count](goal)). -/
noncomputable def drawCount (A : Ω → Prop) [DecidablePred A] {R : ℕ} (w : Fin (R + 1) → Ω) : ℝ :=
  ∑ r, FiniteDesign.ind A (w r)

omit [Fintype Ω] in
lemma drawCount_comp_perm (A : Ω → Prop) [DecidablePred A] {R : ℕ} (σ : Equiv.Perm (Fin (R + 1)))
    (w : Fin (R + 1) → Ω) : drawCount A (w ∘ σ) = drawCount A w :=
  Equiv.sum_comp σ fun r => FiniteDesign.ind A (w r)

/-- **The key identity.** For [an event](hyp:A) of probability `π` under [a design](hyp:D),
[`(R + 1) E[1(W₀ ∈ A)/#{r : W_r ∈ A}] = 1 − (1 − π)^{R+1}`](goal) over `R + 1` iid draws
([replicates](hyp:R)). By exchangeability each draw contributes equally to
`E[∑_r 1(W_r ∈ A)/#{…}] = Pr(some draw in A)`. -/
theorem E_first_div_count (D : FiniteDesign Ω) (A : Ω → Prop) [DecidablePred A] (R : ℕ) :
    ((R : ℝ) + 1) * (repDesign D R).E (fun w => FiniteDesign.ind A (w 0) / drawCount A w)
      = 1 - (1 - D.Pr A) ^ (R + 1) := by
  set P := repDesign D R
  -- each coordinate gives the same expectation
  have hsym : ∀ r : Fin (R + 1), P.E (fun w => FiniteDesign.ind A (w r) / drawCount A w)
      = P.E (fun w => FiniteDesign.ind A (w 0) / drawCount A w) := by
    intro r
    rw [← repDesign_E_comp_perm D R (Equiv.swap 0 r)]
    refine P.E_congr fun w => ?_
    rw [drawCount_comp_perm]
    simp
  -- summing over coordinates gives `Pr(count ≠ 0)`
  have hsum : ∑ r : Fin (R + 1), P.E (fun w => FiniteDesign.ind A (w r) / drawCount A w)
      = P.E (fun w => 1 - ∏ r : Fin (R + 1), (1 - FiniteDesign.ind A (w r))) := by
    rw [← P.E_sum]
    refine P.E_congr fun w => ?_
    rw [← Finset.sum_div]
    change drawCount A w / drawCount A w = _
    by_cases hall : ∀ r, ¬ A (w r)
    · have h0 : drawCount A w = 0 :=
        Finset.sum_eq_zero fun r _ => by simp [FiniteDesign.ind, hall r]
      have h1 : ∏ r : Fin (R + 1), (1 - FiniteDesign.ind A (w r)) = 1 :=
        Finset.prod_eq_one fun r _ => by simp [FiniteDesign.ind, hall r]
      rw [h0, h1]; simp
    · push Not at hall
      obtain ⟨r0, hr0⟩ := hall
      have hpos : 0 < drawCount A w :=
        lt_of_lt_of_le (by simp [FiniteDesign.ind, hr0])
          (Finset.single_le_sum (f := fun r => FiniteDesign.ind A (w r))
            (fun r _ => FiniteDesign.ind_nonneg A (w r)) (Finset.mem_univ r0))
      have h1 : ∏ r : Fin (R + 1), (1 - FiniteDesign.ind A (w r)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r0) (by simp [FiniteDesign.ind, hr0])
      rw [div_self hpos.ne', h1]; simp
  have hprod : P.E (fun w => ∏ r : Fin (R + 1), (1 - FiniteDesign.ind A (w r)))
      = (1 - D.Pr A) ^ (R + 1) := by
    unfold P repDesign
    rw [FiniteDesign.E_prod_prod (fun _ => D) (fun _ ω => 1 - FiniteDesign.ind A ω)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, D.E_sub, D.E_const]
    rfl
  rw [P.E_sub, P.E_const, hprod] at hsum
  rw [← hsum, Finset.sum_congr rfl fun r _ => hsym r, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-! ### The HT estimator with simulated exposure probabilities -/

variable {ι Θ Δ : Type*} [Fintype ι] [DecidableEq Δ]

/-- The [number of replicates](goal) `Xᵢ = ∑_{r=1}^R 1(f(z_r, θᵢ) = d)` giving [unit `i`](hyp:i)
[exposure `d`](hyp:d) under [the exposure mapping](hyp:f,θ). -/
noncomputable def repCount (f : Ω → Θ → Δ) (θ : ι → Θ) (i : ι) (d : Δ) {R : ℕ}
    (w : Fin (R + 1) → Ω) : ℝ :=
  ∑ r : Fin R, expoInd f θ i d (w r.succ)

/-- The paper's [smoothed simulation estimate](goal) `π̂ᵢ(d) = (Xᵢ + 1)/(R + 1)`. -/
noncomputable def propHat (f : Ω → Θ → Δ) (θ : ι → Θ) (i : ι) (d : Δ) {R : ℕ}
    (w : Fin (R + 1) → Ω) : ℝ :=
  (repCount f θ i d w + 1) / ((R : ℝ) + 1)

/-- The [HT total with simulated exposure probabilities](goal)
`ŷᵀ_{HT,R}(d) = ∑ᵢ 1(Dᵢ = d) Yᵢ/π̂ᵢ(d)` (§4), where the experiment's assignment is `w 0`. -/
noncomputable def htTotalSim (y : ι → Δ → ℝ) (f : Ω → Θ → Δ) (θ : ι → Θ) (d : Δ) {R : ℕ}
    (w : Fin (R + 1) → Ω) : ℝ :=
  ∑ i, expoInd f θ i d (w 0) * Yobs y f θ i (w 0) / propHat f θ i d w

/-- **The expectation (proof of Proposition 4.1, first display).** Over the experiment and [`R`
independent replicates](hyp:R) of [the design](hyp:D), [`E ŷᵀ_{HT,R}(d) = ∑ᵢ yᵢ(d)[1 − (1 −
πᵢ(d))^{R+1}]`](goal). -/
theorem E_htTotalSim (D : FiniteDesign Ω) (y : ι → Δ → ℝ) (f : Ω → Θ → Δ) (θ : ι → Θ) (d : Δ)
    (R : ℕ) :
    (repDesign D R).E (htTotalSim y f θ d (R := R))
      = ∑ i, y i d * (1 - (1 - prop D f θ i d) ^ (R + 1)) := by
  unfold htTotalSim
  rw [FiniteDesign.E_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show prop D f θ i d = D.Pr (fun ω => expo f θ i ω = d) from rfl,
    ← E_first_div_count D (fun ω => expo f θ i ω = d) R, ← FiniteDesign.E_const_mul,
    ← FiniteDesign.E_const_mul]
  refine (repDesign D R).E_congr fun w => ?_
  have hcount : drawCount (fun ω => expo f θ i ω = d) w
      = expoInd f θ i d (w 0) + repCount f θ i d w := by
    unfold drawCount repCount expoInd
    rw [Fin.sum_univ_succ]
  rw [hcount]
  unfold propHat
  change expoInd f θ i d (w 0) * Yobs y f θ i (w 0) / _ = _ * (_ * (expoInd f θ i d (w 0) / _))
  rw [expoInd_mul_Yobs]
  unfold expoInd FiniteDesign.ind
  by_cases h : expo f θ i (w 0) = d
  · simp only [h, if_true]
    have : 0 ≤ repCount f θ i d w :=
      Finset.sum_nonneg fun r _ => FiniteDesign.ind_nonneg _ _
    field_simp
    ring
  · simp [h]

/-- **Proposition 4.1, the bias.** [`E ŷᵀ_{HT,R}(d) − yᵀ(d) = −∑ᵢ yᵢ(d)(1 − πᵢ(d))^{R+1}`](goal)
for [any design, mapping, outcomes and number of replicates](hyp:D,y,f,θ,d,R). -/
theorem E_htTotalSim_sub_eq (D : FiniteDesign Ω) (y : ι → Δ → ℝ) (f : Ω → Θ → Δ)
    (θ : ι → Θ) (d : Δ) (R : ℕ) :
    (repDesign D R).E (htTotalSim y f θ d (R := R)) - ∑ i, y i d
      = -∑ i, y i d * (1 - prop D f θ i d) ^ (R + 1) := by
  rw [E_htTotalSim, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Proposition 4.1, corrected.** If [all outcomes `yᵢ(d)` have the same sign](hyp:hsign) and
[`π₀ = minᵢ πᵢ(d)`](hyp:hπ0,hmin), then [the relative bias is at most
`(1 − π₀)^{R+1}`](goal). (With `yᵀ(d) = 0` both sides are read with `x/0 = 0`; then all
`yᵢ(d) = 0` and the bias is `0`.) -/
theorem abs_relBias_htTotalSim_le_of_sameSign (D : FiniteDesign Ω) (y : ι → Δ → ℝ) (f : Ω → Θ → Δ)
    (θ : ι → Θ) (d : Δ) (R : ℕ)
    (hsign : (∀ i, 0 ≤ y i d) ∨ (∀ i, y i d ≤ 0)) (π0 : ℝ)
    (hπ0 : ∀ i, π0 ≤ prop D f θ i d) (hmin : ∃ i, prop D f θ i d = π0) :
    |((repDesign D R).E (htTotalSim y f θ d (R := R)) - ∑ i, y i d) / ∑ i, y i d|
      ≤ (1 - π0) ^ (R + 1) := by
  rw [E_htTotalSim_sub_eq]
  have hw : ∀ i, 0 ≤ (1 - prop D f θ i d) ^ (R + 1) ∧
      (1 - prop D f θ i d) ^ (R + 1) ≤ (1 - π0) ^ (R + 1) := fun i =>
    ⟨pow_nonneg (sub_nonneg.mpr (D.Pr_le_one _)) _,
      pow_le_pow_left₀ (sub_nonneg.mpr (D.Pr_le_one _)) (sub_le_sub_left (hπ0 i) 1) _⟩
  have hπ1 : 0 ≤ (1 - π0) ^ (R + 1) := by
    obtain ⟨i0, hi0⟩ := hmin
    exact pow_nonneg (sub_nonneg.mpr (hi0 ▸ D.Pr_le_one _)) _
  -- reduce to nonnegative outcomes
  have key : ∀ v : ι → ℝ, (∀ i, 0 ≤ v i) →
      |-∑ i, v i * (1 - prop D f θ i d) ^ (R + 1)| ≤ |∑ i, v i| * (1 - π0) ^ (R + 1) := by
    intro v hv
    rw [abs_neg, abs_of_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hv i) (hw i).1),
      abs_of_nonneg (Finset.sum_nonneg fun i _ => hv i), Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hw i).2 (hv i)
  have key' : |-∑ i, y i d * (1 - prop D f θ i d) ^ (R + 1)|
      ≤ |∑ i, y i d| * (1 - π0) ^ (R + 1) := by
    rcases hsign with h | h
    · exact key (fun i => y i d) h
    · have := key (fun i => -y i d) fun i => neg_nonneg.mpr (h i)
      simp only [neg_mul, Finset.sum_neg_distrib, neg_neg, abs_neg] at this ⊢
      exact this
  rw [abs_div]
  rcases eq_or_ne (∑ i, y i d) 0 with h0 | h0
  · rw [h0, abs_zero, div_zero]
    exact hπ1
  · rw [div_le_iff₀ (abs_pos.mpr h0), mul_comm]
    exact key'

/-- **Proposition 4.1 is false for outcomes of mixed sign.** A uniform design on four
assignments; unit `0` has exposure `d` on two of them (`π₀ = 1/2`), unit `1` on three
(`π₁ = 3/4`); `y = (1, −1/2)`, so `yᵀ = 1/2`. Both probabilities are in `(0, 1)`, the minimum is
`π₀ = 1/2`, and [for every number of replicates `R` the relative bias `2(1/2)^{R+1} −
(1/4)^{R+1}` exceeds the claimed bound `(1 − π₀)^{R+1} = (1/2)^{R+1}`](goal). -/
theorem htTotalSim_relBias_counterexample :
    ∃ (D : FiniteDesign (Fin 4)) (f : Fin 4 → Fin 2 → Bool) (y : Fin 2 → Bool → ℝ),
      (∀ i, 0 < prop D f id i true ∧ prop D f id i true < 1) ∧
      (∀ i, 1 / 2 ≤ prop D f id i true) ∧ prop D f id 0 true = 1 / 2 ∧
      ∀ R : ℕ, (1 - 1 / 2 : ℝ) ^ (R + 1)
        < |((repDesign D R).E (htTotalSim y f id true (R := R)) - ∑ i, y i true)
            / ∑ i, y i true| := by
  let D : FiniteDesign (Fin 4) :=
    ⟨fun _ => 1 / 4, fun _ => by norm_num, by rw [Fin.sum_univ_four]; norm_num⟩
  let f : Fin 4 → Fin 2 → Bool := fun ω i => decide (ω.val < i.val + 2)
  let y : Fin 2 → Bool → ℝ := fun i _ => if i = 0 then 1 else -1 / 2
  have hp0 : prop D f id 0 true = 1 / 2 := by
    unfold prop FiniteDesign.Pr FiniteDesign.E FiniteDesign.ind expo
    simp [Fin.sum_univ_four, D, f]; norm_num
  have hp1 : prop D f id 1 true = 3 / 4 := by
    unfold prop FiniteDesign.Pr FiniteDesign.E FiniteDesign.ind expo
    simp [Fin.sum_univ_four, D, f]; norm_num
  refine ⟨D, f, y, fun i => ?_, fun i => ?_, hp0, fun R => ?_⟩
  · fin_cases i
    · rw [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl, hp0]; norm_num
    · rw [show ((⟨1, by norm_num⟩ : Fin 2)) = 1 from rfl, hp1]; norm_num
  · fin_cases i
    · rw [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl, hp0]
    · rw [show ((⟨1, by norm_num⟩ : Fin 2)) = 1 from rfl, hp1]; norm_num
  · rw [E_htTotalSim_sub_eq, Fin.sum_univ_two, Fin.sum_univ_two, hp0, hp1]
    simp only [y, if_true, show ((1 : Fin 2) = 0) = False from by decide, if_false]
    have h4 : ((1 : ℝ) - 3 / 4) ^ (R + 1) < (1 - 1 / 2) ^ (R + 1) :=
      pow_lt_pow_left₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero R)
    have hnn : 0 ≤ ((1 : ℝ) - 3 / 4) ^ (R + 1) := pow_nonneg (by norm_num) _
    rw [show -(1 * (1 - 1 / 2 : ℝ) ^ (R + 1) + -1 / 2 * (1 - 3 / 4) ^ (R + 1)) / (1 + -1 / 2)
        = -(2 * (1 - 1 / 2 : ℝ) ^ (R + 1) - (1 - 3 / 4) ^ (R + 1)) by ring,
      abs_neg, abs_of_pos (by linarith)]
    linarith

end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib

@[deprecated (since := "2026-12-13")] alias aronow_samii_prop_4_1_bias := E_htTotalSim_sub_eq
@[deprecated (since := "2026-12-13")]
alias aronow_samii_prop_4_1 := abs_relBias_htTotalSim_le_of_sameSign
@[deprecated (since := "2026-12-13")]
alias prop_4_1_counterexample := htTotalSim_relBias_counterexample

end ExperimentLib
