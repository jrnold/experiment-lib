/-
Li & Wager (arXiv:2007.13302v6), Lemma 2 (`lemm:direct`) and Theorem 4 (`theo:directCLT`) for the
Horvitz–Thompson estimator of the direct effect, design-based and conditional on the graph. The
Hájek halves are not formalized. See `docs/notes/li-wager-proof-check.md`.

The paper's randomness is the graph (a graphon, Assumptions 2 and 4), the outcome functions and the
assignment. Here the graph and the outcome functions are a fixed sequence and only the
Bernoulli(`π`) assignment is random, the route Park & Wager (arXiv:2603.25032) used for their
Theorem 1: an exact linearization, an Efron–Stein bound on the remainder, Lyapunov's CLT for the
independent linear term and Slutsky.

* The bridge: Li & Wager's treated fraction `Mᵢ/Nᵢ` (with `0/0 = 0`) is Park & Wager's share
  (`fracTreated_eq_share`), so the anonymous-interference outcomes, the HT estimator, the direct
  effect and the linear coefficient `Rᵢ + Qᵢ` agree (`lw_anonOutcome_eq_pw`, `lw_ht_eq_htPW`,
  `lw_ade_eq_adePW`, `lw_psi_eq`).
* Lemma 2 (HT) as a second-moment bound: `E[(τ̂ᴴᵀ − τ̄ − (1/n)∑(Rᵢ + Qᵢ)(Wᵢ − π))²]` is at most a
  constant times the paper's `δ² = B²/(n minᵢNᵢ) + B² ∑ᵢⱼ γᵢⱼ/(n² minᵢNᵢ³)`
  (`E_htEst_remainder_sq_le`), hence `O_p(δ)` by Chebyshev (`Pr_htEst_remainder_ge_le`).
* Theorem 4 (HT) with the limiting variance as a hypothesis (`htEst_clt_of_tendsto_var`).
-/
module

public import ExperimentLib.Papers.LiWager.LemmaDirect
public import ExperimentLib.Statistics.DesignBased.AnonymousInterference.HTCLT

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators
open Causalean.Experimentation.DesignBased
open Causalean.Experimentation.UnknownInterference (htEst htSummand)
open ExperimentLib.Statistics.DesignBased (Pr_le_E_sq)
open ExperimentLib.Statistics.DesignBased.AnonymousInterference (share htPW adePW bern
  adePW_eq_ade share_ownFree psi rPart qPart linHT centeredLin ClassF E_remHT_sq_le
  taylorFlip_of_classF abs_aCoef_le remHT gamma sum_gamma_eq degC_eq_card
  tendstoInDistribution_htPW_of_var)
open ExperimentLib.Statistics.DesignBased.AnonymousInterference renaming anonOutcome → anonOutcomePW

namespace ExperimentLib

variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### The bridge to Park & Wager's setting -/

omit [Fintype U] in
/-- **Li & Wager's `Mᵢ/Nᵢ` (with `0/0 = 0`) is Park & Wager's share** `∑_{j ∼ i} Wⱼ / max 1 Nᵢ`. -/
theorem fracTreated_eq_share (G : Graph U) (z : U → Bool) (i : U) :
    fracTreated G z i = share G z i := by
  unfold fracTreated share numTreatedNbrs degR
  by_cases h : (G.N i).Nonempty
  · rw [degC_eq_card G h]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp

omit [Fintype U] in
/-- The anonymous-interference outcomes of the two papers agree. -/
theorem lw_anonOutcome_eq_pw (G : Graph U) (f : U → Bool → ℝ → ℝ) :
    anonOutcome G f = anonOutcomePW (share G) f := by
  funext i z
  simp [anonOutcome, anonOutcomePW, fracTreated_eq_share]

omit [DecidableEq U] in
/-- The HT estimator (eq. `HT`) is Park & Wager's `htPW`. -/
theorem lw_ht_eq_htPW [DecidableEq U] (G : Graph U) (f : U → Bool → ℝ → ℝ) (π : ℝ)
    (z : U → Bool) :
    htEst (fun _ : U => π) (anonOutcome G f) z = htPW π (share G) f z := by
  rw [lw_anonOutcome_eq_pw]
  rfl

/-- The direct effect `τ̄_DIR` (eq. `HH`) under Bernoulli(`π`) is Park & Wager's `τ̄`. -/
theorem lw_ade_eq_adePW (G : Graph U) (f : U → Bool → ℝ → ℝ) (π : ℝ) (h0 : 0 ≤ π) (h1 : π ≤ 1) :
    ade (bernC π h0 h1) (anonOutcome G f)
      = adePW (bern U π h0 h1) (share G) f := by
  rw [lw_anonOutcome_eq_pw, adePW_eq_ade _ _ (share_ownFree G)]

omit [Fintype U] in
/-- With every unit having a neighbor, `Rᵢ + Qᵢ` (`lwR`, `lwQ`) is Park & Wager's `ψᵢ`. -/
theorem lw_psi_eq (G : Graph U) (hN : ∀ i, (G.N i).Nonempty) (f : U → Bool → ℝ → ℝ)
    (d : U → Bool → ℝ) (π : ℝ) (i : U) :
    lwR f π i + lwQ G d i = psi G f d π i := by
  unfold lwR lwQ psi rPart qPart degR
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [degC_eq_card G (hN j)]

/-- With every unit having a neighbor, Lemma 2's linear term `(1/n)∑(Wᵢ − π)(Rᵢ + Qᵢ)` is Park &
Wager's `linHT`. -/
theorem lw_lin_eq (G : Graph U) (hN : ∀ i, (G.N i).Nonempty) (f : U → Bool → ℝ → ℝ)
    (d : U → Bool → ℝ) (π : ℝ) (z : U → Bool) :
    lwLin G f d π z = linHT G f d π z := by
  unfold lwLin linHT centeredLin
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lw_psi_eq G hN]
  ring

/-! ### Lemma 2 for HT: the remainder's second moment -/

/-- **Lemma 2 (`lemm:direct`) for HT, as a second-moment bound.** Under Bernoulli(`π`),
`0 < π < 1`, with outcome functions in the class `ℱ` (values and first two derivatives bounded by
`C ≥ 0` on `[0, 1]`, Assumption 5 without the third derivative) and every degree at least `δ > 0`,
with `W = 1/π + 1/(1 − π)` and `A = CW`,
`E[(τ̂ᴴᵀ − τ̄_DIR − (1/n)∑ᵢ(Rᵢ + Qᵢ)(Wᵢ − π))²]
  ≤ 4((A² + 4W²C²)/(nδ) + (A² + 10W²C²) ∑ᵢⱼ γᵢⱼ/(n²δ³))`,
`γᵢⱼ` the number of common neighbors: the square of the paper's `δ` (eq. `delta`) up to a constant.
-/
theorem E_htEst_remainder_sq_le (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) (G : Graph U)
    (f f' f'' : U → Bool → ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ i w, ClassF C (f i w) (f' i w) (f'' i w)) (δ : ℝ) (hδ : 0 < δ)
    (hdeg : ∀ i, δ ≤ degR G i) (hn : 0 < Fintype.card U) :
    (bernC π hπ0.le hπ1.le).E (fun z => (htEst (fun _ : U => π) (anonOutcome G f) z
        - ade (bernC π hπ0.le hπ1.le) (anonOutcome G f) - lwLin G f (fun i w => f' i w π) π z) ^ 2)
      ≤ 4 * (((C * (1 / π + 1 / (1 - π))) ^ 2 + 4 * (1 / π + 1 / (1 - π)) ^ 2 * C ^ 2)
            / ((Fintype.card U : ℝ) * δ)
          + ((C * (1 / π + 1 / (1 - π))) ^ 2 + 10 * (1 / π + 1 / (1 - π)) ^ 2 * C ^ 2)
            * ((∑ i, ∑ j, gamma G i j : ℕ) : ℝ) / ((Fintype.card U : ℝ) ^ 2 * δ ^ 3)) := by
  set W := 1 / π + 1 / (1 - π) with hW
  set A := C * W with hA
  set n : ℝ := (Fintype.card U : ℝ) with hn_def
  have hn0 : 0 < n := Nat.cast_pos.mpr hn
  have hN : ∀ i, (G.N i).Nonempty := fun i =>
    Finset.card_pos.mp (by have := hδ.trans_le (hdeg i); unfold degR at this; exact_mod_cast this)
  have hI : π ∈ Set.Icc (0 : ℝ) 1 := ⟨hπ0.le, hπ1.le⟩
  have hrem := E_remHT_sq_le π hπ0 hπ1 G f (fun i w => f' i w π) C A δ hC
    (taylorFlip_of_classF f f' f'' C π hI hF) hδ hdeg
    (fun i => abs_aCoef_le π hπ0 hπ1 C f f' f'' hF i)
  have hcongr : ∀ z, (htEst (fun _ : U => π) (anonOutcome G f) z
        - ade (bernC π hπ0.le hπ1.le) (anonOutcome G f) - lwLin G f (fun i w => f' i w π) π z) ^ 2
      = remHT π hπ0.le hπ1.le G f (fun i w => f' i w π) z ^ 2 := by
    intro z
    rw [lw_ht_eq_htPW, lw_ade_eq_adePW, lw_lin_eq G hN]
    rfl
  rw [FiniteDesign.E_congr _ hcongr]
  refine hrem.trans ?_
  have hγ : ((∑ i, ∑ j, gamma G i j : ℕ) : ℝ) = ∑ k, ((G.N k).card : ℝ) ^ 2 := by
    rw [sum_gamma_eq]; push_cast; rfl
  rw [hγ]
  have hk : ∀ k, A ^ 2 * ((G.N k).card : ℝ) / δ ^ 2 ≤ A ^ 2 * ((G.N k).card : ℝ) ^ 2 / δ ^ 3 := by
    intro k
    have hd : δ ≤ ((G.N k).card : ℝ) := hdeg k
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : A ^ 2 * ((G.N k).card : ℝ) * δ ^ 3 * δ ≤ A ^ 2 * ((G.N k).card : ℝ) ^ 2 * δ ^ 2 * δ := by
      have h1 : 0 ≤ A ^ 2 * ((G.N k).card : ℝ) * δ ^ 3 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hd h1]
    nlinarith [this]
  have hsum : ∑ k, ((A ^ 2 + 4 * W ^ 2 * C ^ 2) / δ + A ^ 2 * ((G.N k).card : ℝ) / δ ^ 2
        + 10 * W ^ 2 * C ^ 2 * ((G.N k).card : ℝ) ^ 2 / δ ^ 3)
      ≤ n * ((A ^ 2 + 4 * W ^ 2 * C ^ 2) / δ)
        + (A ^ 2 + 10 * W ^ 2 * C ^ 2) * (∑ k, ((G.N k).card : ℝ) ^ 2) / δ ^ 3 := by
    calc _ ≤ ∑ k, ((A ^ 2 + 4 * W ^ 2 * C ^ 2) / δ + A ^ 2 * ((G.N k).card : ℝ) ^ 2 / δ ^ 3
          + 10 * W ^ 2 * C ^ 2 * ((G.N k).card : ℝ) ^ 2 / δ ^ 3) :=
          Finset.sum_le_sum fun k _ => by linarith [hk k]
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum]
          ring
  calc 4 / n ^ 2 * ∑ k, ((A ^ 2 + 4 * W ^ 2 * C ^ 2) / δ + A ^ 2 * ((G.N k).card : ℝ) / δ ^ 2
        + 10 * W ^ 2 * C ^ 2 * ((G.N k).card : ℝ) ^ 2 / δ ^ 3)
      ≤ 4 / n ^ 2 * (n * ((A ^ 2 + 4 * W ^ 2 * C ^ 2) / δ)
        + (A ^ 2 + 10 * W ^ 2 * C ^ 2) * (∑ k, ((G.N k).card : ℝ) ^ 2) / δ ^ 3) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by field_simp

/-- **Lemma 2 for HT in the paper's `O_p` form.** Under the hypotheses of `E_htEst_remainder_sq_le`,
for every `t > 0` the probability that the remainder exceeds `t` is at most the bound of
`E_htEst_remainder_sq_le` divided by `t²`. -/
theorem Pr_htEst_remainder_ge_le (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) (G : Graph U)
    (f f' f'' : U → Bool → ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ i w, ClassF C (f i w) (f' i w) (f'' i w)) (δ : ℝ) (hδ : 0 < δ)
    (hdeg : ∀ i, δ ≤ degR G i) (hn : 0 < Fintype.card U) (t : ℝ) (ht : 0 < t) :
    (bernC π hπ0.le hπ1.le).Pr (fun z => t ≤ |htEst (fun _ : U => π) (anonOutcome G f) z
        - ade (bernC π hπ0.le hπ1.le) (anonOutcome G f) - lwLin G f (fun i w => f' i w π) π z|)
      ≤ 4 * (((C * (1 / π + 1 / (1 - π))) ^ 2 + 4 * (1 / π + 1 / (1 - π)) ^ 2 * C ^ 2)
            / ((Fintype.card U : ℝ) * δ)
          + ((C * (1 / π + 1 / (1 - π))) ^ 2 + 10 * (1 / π + 1 / (1 - π)) ^ 2 * C ^ 2)
            * ((∑ i, ∑ j, gamma G i j : ℕ) : ℝ) / ((Fintype.card U : ℝ) ^ 2 * δ ^ 3))
          / t ^ 2 :=
  (Pr_le_E_sq _ _ ht).trans (div_le_div_of_nonneg_right
    (E_htEst_remainder_sq_le π hπ0 hπ1 G f f' f'' C hC hF δ hδ hdeg hn) (by positivity))

/-! ### Theorem 4 for HT -/

/-- **Theorem 4 (`theo:directCLT`) for HT, conditional on the graph, with the limiting variance as
a hypothesis.** Fix `π ∈ (0, 1)` and a deterministic sequence of graphs `Gₙ` on `n` units with
outcome functions in `ℱ` (`C ≥ 0`). Suppose `nρₙ → ∞` with `ρₙ > 0`, and eventually
`∑ᵢ Nᵢ⁴ ≤ C′n⁵ρₙ⁴` and `minᵢ Nᵢ ≥ c′nρₙ` (what the graphon model gives with high probability
under `G_lower_bound`, `rate_of_rhon_large` and a fourth graphon moment; the paper assumes only
the first two moments), and that the variance of the linear term converges,
`π(1 − π)(1/n)∑ᵢ(Rᵢ + Qᵢ)² → V`. Then, under Bernoulli(`π`) assignment only,
`√n(τ̂ᴴᵀ − τ̄_DIR) → N(0, V)` in distribution. The paper's
`V = π(1 − π)E[(Rᵢ + Qᵢ)²]` with the graphon `Qᵢ` is the identification that is not formalized:
the paper proves the convergence, here it is assumed. -/
theorem htEst_clt_of_tendsto_var (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) (G : ∀ n, Graph (Fin n))
    (f f' f'' : ∀ n, Fin n → Bool → ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ n i w, ClassF C (f n i w) (f' n i w) (f'' n i w))
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n) (hnρ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop atTop)
    (C' c' : ℝ) (hC' : 0 ≤ C') (hc' : 0 < c')
    (h3a : ∀ᶠ n : ℕ in atTop, ∑ i, degR (G n) i ^ 4 ≤ C' * (n : ℝ) ^ 5 * ρ n ^ 4)
    (h3b : ∀ᶠ n : ℕ in atTop, ∀ i, c' * (n : ℝ) * ρ n ≤ degR (G n) i)
    (V : ℝ≥0)
    (hvar : Tendsto (fun n : ℕ => π * (1 - π) * ((1 / (n : ℝ)) *
      ∑ i, (lwR (f n) π i + lwQ (G n) (fun i w => f' n i w π) i) ^ 2)) atTop (𝓝 (V : ℝ)))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 V) P') :
    TendstoInDistribution (fun (n : ℕ) z => Real.sqrt (n : ℝ) *
        (htEst (fun _ : Fin n => π) (anonOutcome (G n) (f n)) z
          - ade (bernC π hπ0.le hπ1.le) (anonOutcome (G n) (f n))))
      atTop Z (fun n => (bernC (U := Fin n) π hπ0.le hπ1.le).toMeasure) P' := by
  have hvar' : Tendsto (fun n : ℕ => π * (1 - π) * ((1 / (n : ℝ)) *
      ∑ i, psi (G n) (f n) (fun i w => f' n i w π) π i ^ 2)) atTop (𝓝 (V : ℝ)) := by
    refine hvar.congr' ?_
    filter_upwards [h3b, eventually_ge_atTop 1] with n hb hn1
    have hN : ∀ i, ((G n).N i).Nonempty := fun i => by
      have hpos : 0 < c' * (n : ℝ) * ρ n := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        have := hρ n
        positivity
      have := hpos.trans_le (hb i)
      unfold degR at this
      exact Finset.card_pos.mp (by exact_mod_cast this)
    simp only [lw_psi_eq (G n) hN]
  have h := tendstoInDistribution_htPW_of_var π hπ0 hπ1 G f f' f'' C hC hF ρ hρ hnρ
    C' c' hC' hc' h3a h3b V hvar' hZ
  convert h using 3 with n z
  rw [lw_ht_eq_htPW, lw_ade_eq_adePW]

end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib

@[deprecated (since := "2026-12-13")] alias lw_lemma2_ht_sq := E_htEst_remainder_sq_le
@[deprecated (since := "2026-12-13")] alias lw_lemma2_ht_prob := Pr_htEst_remainder_ge_le
@[deprecated (since := "2026-12-13")] alias lw_theorem4_ht_of_var := htEst_clt_of_tendsto_var

end ExperimentLib
