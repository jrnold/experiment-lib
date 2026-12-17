module

public import ExperimentLib.Statistics.DesignBased.AnonymousInterference.CLT
public import ExperimentLib.Statistics.DesignBased.AnonymousInterference.Linearization

/-!
# Asymptotic normality of the Horvitz–Thompson estimator under anonymous interference

Park and Wager's Theorem 1 for the Horvitz–Thompson estimator ([parkwager2026]), design-based, on
a fixed sequence of graphs, with the limiting variance as a hypothesis. It is also the route by
which Li and Wager's Theorem 4 ([liwager2022]) is formalized conditional on the graph.

## Main results

* `n_E_remHT_sq_le`: under Bernoulli(`π`), outcome functions in `ℱ`, `∑ᵢ degᵢ⁴ ≤ C′ n⁵ ρ⁴` and
  every degree at least `c′ n ρ`, `n E[remainder²] ≤ 4 M₁/(n ρ)`.
* `sum_psi_four_le`: under the same hypotheses, `(1/n²) ∑ᵢ ψᵢ⁴ ≤ M₂/n`.
* `tendstoInDistribution_htPW_of_var`: if moreover `n ρₙ → ∞` and
  `π(1 − π)(1/n) ∑ᵢ ψᵢ² → V`, then `√n (τ̂_HT − τ̄) → N(0, V)` in distribution under the design
  alone.

## Implementation notes

Moved from `Papers/ParkWager/Theorem1.lean` (JRN-755). Park and Wager's Theorem 1 adds that
cut-norm convergence with their Condition 2 forces `V = V^HT_{L,ℓ,π}`; that identification is not
formalized.

## References

* [liwager2022]
* [parkwager2026]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Statistics.DesignBased.AnonymousInterference

variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### Real-number algebra -/

lemma rem_rate (n ρ c' a b e S1 S2 s4 s2 : ℝ) (hn : 0 < n) (hρ : 0 < ρ) (hc : 0 < c')
    (hb : 0 ≤ b) (he : 0 ≤ e) (hS1 : S1 ≤ s4 * n ^ 2 * ρ) (hS2 : S2 ≤ s2 * n ^ 3 * ρ ^ 2) :
    a / (c' * n * ρ) + b * S1 / (n * (c' * n * ρ) ^ 2) + e * S2 / (n * (c' * n * ρ) ^ 3)
      ≤ (a / c' + b * s4 / c' ^ 2 + e * s2 / c' ^ 3) / (n * ρ) := by
  have h1 : b * S1 / (n * (c' * n * ρ) ^ 2) ≤ b * s4 / c' ^ 2 / (n * ρ) := by
    calc b * S1 / (n * (c' * n * ρ) ^ 2) ≤ b * (s4 * n ^ 2 * ρ) / (n * (c' * n * ρ) ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS1 hb) (by positivity)
      _ = _ := by field_simp
  have h2 : e * S2 / (n * (c' * n * ρ) ^ 3) ≤ e * s2 / c' ^ 3 / (n * ρ) := by
    calc e * S2 / (n * (c' * n * ρ) ^ 3) ≤ e * (s2 * n ^ 3 * ρ ^ 2) / (n * (c' * n * ρ) ^ 3) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS2 he) (by positivity)
      _ = _ := by field_simp
  have h0 : a / (c' * n * ρ) = a / c' / (n * ρ) := by field_simp
  rw [add_div, add_div, h0]
  linarith

lemma add_pow_four_le (a b : ℝ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h2 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have h2' : 0 ≤ (a + b) ^ 2 := sq_nonneg _
  have h4 : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  calc (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 := by ring
    _ ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 := pow_le_pow_left₀ h2' h2 2
    _ = 4 * (a ^ 2 + b ^ 2) ^ 2 := by ring
    _ ≤ 4 * (2 * (a ^ 4 + b ^ 4)) := by linarith
    _ = 8 * (a ^ 4 + b ^ 4) := by ring

/-! ### Coefficient bounds from the class `ℱ` -/

section Bounds

variable (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) (C : ℝ)
include hπ0 hπ1

omit [Fintype U] [DecidableEq U] in
lemma abs_aCoef_le (f f' f'' : U → Bool → ℝ → ℝ)
    (hF : ∀ i w, ClassF C (f i w) (f' i w) (f'' i w)) (i : U) :
    |aCoef (fun i w => f' i w π) π i| ≤ C * (1 / π + 1 / (1 - π)) := by
  have hI : π ∈ Set.Icc (0 : ℝ) 1 := ⟨hπ0.le, hπ1.le⟩
  have hq : 0 < 1 - π := sub_pos.mpr hπ1
  unfold aCoef
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_div, abs_of_pos hπ0, abs_of_pos hq]
  have h1 := (hF i true).bound1 π hI
  have h2 := (hF i false).bound1 π hI
  calc |f' i true π| / π + |f' i false π| / (1 - π) ≤ C / π + C / (1 - π) :=
        add_le_add (div_le_div_of_nonneg_right h1 hπ0.le) (div_le_div_of_nonneg_right h2 hq.le)
    _ = _ := by ring

omit [Fintype U] [DecidableEq U] in
lemma abs_rPart_le (f f' f'' : U → Bool → ℝ → ℝ)
    (hF : ∀ i w, ClassF C (f i w) (f' i w) (f'' i w)) (i : U) :
    |rPart f π i| ≤ C * (1 / π + 1 / (1 - π)) := by
  have hI : π ∈ Set.Icc (0 : ℝ) 1 := ⟨hπ0.le, hπ1.le⟩
  have hq : 0 < 1 - π := sub_pos.mpr hπ1
  unfold rPart
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_div, abs_of_pos hπ0, abs_of_pos hq]
  have h1 := (hF i true).bound0 π hI
  have h2 := (hF i false).bound0 π hI
  calc |f i true π| / π + |f i false π| / (1 - π) ≤ C / π + C / (1 - π) :=
        add_le_add (div_le_div_of_nonneg_right h1 hπ0.le) (div_le_div_of_nonneg_right h2 hq.le)
    _ = _ := by ring

omit [Fintype U] in
/-- `|ψᵢ| ≤ C W + 2C degᵢ/δ` when [every degree is at least `δ > 0`](hyp:hδ,hdeg). -/
lemma abs_psi_le (G : Graph U) (f f' f'' : U → Bool → ℝ → ℝ)
    (hF : ∀ i w, ClassF C (f i w) (f' i w) (f'' i w)) {δ : ℝ} (hδ : 0 < δ)
    (hdeg : ∀ i, δ ≤ ((G.N i).card : ℝ)) (i : U) :
    |psi G f (fun i w => f' i w π) π i|
      ≤ C * (1 / π + 1 / (1 - π)) + 2 * C * ((G.N i).card : ℝ) / δ := by
  have hI : π ∈ Set.Icc (0 : ℝ) 1 := ⟨hπ0.le, hπ1.le⟩
  unfold psi
  refine (abs_add_le _ _).trans (add_le_add (abs_rPart_le π hπ0 hπ1 C f f' f'' hF i) ?_)
  unfold qPart
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hj : ∀ j ∈ G.N i, |(f' j true π - f' j false π) / G.degC j| ≤ 2 * C / δ := by
    intro j _
    have hN : (G.N j).Nonempty := Finset.card_pos.mp (by exact_mod_cast hδ.trans_le (hdeg j))
    have hd : δ ≤ G.degC j := (hdeg j).trans_eq (degC_eq_card G hN).symm
    rw [abs_div, abs_of_pos (G.degC_pos j)]
    have h1 := (hF j true).bound1 π hI
    have h2 := (hF j false).bound1 π hI
    have hnum : |f' j true π - f' j false π| ≤ 2 * C := by
      have := abs_sub (f' j true π) (f' j false π); linarith
    have hC : 0 ≤ 2 * C := (abs_nonneg _).trans hnum
    calc |f' j true π - f' j false π| / G.degC j ≤ 2 * C / G.degC j :=
          div_le_div_of_nonneg_right hnum (G.degC_pos j).le
      _ ≤ 2 * C / δ := div_le_div_of_nonneg_left hC hδ hd
  refine (Finset.sum_le_sum hj).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

end Bounds

/-! ### The rates under Conditions 1(a) and 3 -/

/-- **The remainder rate.** Under [Bernoulli(`π`)](hyp:hπ0,hπ1), [outcome functions in
`ℱ`](hyp:hF) with [`C ≥ 0`](hyp:hC), [`∑ᵢ degᵢ⁴ ≤ C′ n⁵ ρ⁴`](hyp:hC',h3a) and [every degree at least
`c′ n ρ > 0`](hyp:hc',hρ,h3b), [`n E[(τ̂_HT − τ̄ − (1/n) ∑ ψᵢ (Wᵢ − π))²] ≤ 4 M₁/(n ρ)`](goal)
with `M₁` depending only on `π, C, C′, c′`. -/
theorem n_E_remHT_sq_le (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) (G : Graph U)
    (f f' f'' : U → Bool → ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ i w, ClassF C (f i w) (f' i w) (f'' i w)) (ρ C' c' : ℝ) (hρ : 0 < ρ) (hC' : 0 ≤ C')
    (hc' : 0 < c') (hn : 0 < Fintype.card U)
    (h3a : ∑ i, ((G.N i).card : ℝ) ^ 4 ≤ C' * (Fintype.card U : ℝ) ^ 5 * ρ ^ 4)
    (h3b : ∀ i, c' * (Fintype.card U : ℝ) * ρ ≤ ((G.N i).card : ℝ)) :
    (Fintype.card U : ℝ) * (bern U π hπ0.le hπ1.le).E
        (fun z => remHT π hπ0.le hπ1.le G f (fun i w => f' i w π) z ^ 2)
      ≤ 4 * (((C * (1 / π + 1 / (1 - π))) ^ 2 + 4 * (1 / π + 1 / (1 - π)) ^ 2 * C ^ 2) / c'
          + (C * (1 / π + 1 / (1 - π))) ^ 2 * Real.sqrt (Real.sqrt C') / c' ^ 2
          + 10 * (1 / π + 1 / (1 - π)) ^ 2 * C ^ 2 * Real.sqrt C' / c' ^ 3)
        / ((Fintype.card U : ℝ) * ρ) := by
  set n : ℝ := (Fintype.card U : ℝ) with hndef
  have hn0 : 0 < n := Nat.cast_pos.mpr hn
  set W := 1 / π + 1 / (1 - π) with hW
  set A := C * W with hA
  set δ := c' * n * ρ with hδdef
  have hδ : 0 < δ := by positivity
  have hI : π ∈ Set.Icc (0 : ℝ) 1 := ⟨hπ0.le, hπ1.le⟩
  have hbound := E_remHT_sq_le π hπ0 hπ1 G f (fun i w => f' i w π) C A δ hC
    (taylorFlip_of_classF f f' f'' C π hI hF) hδ h3b (abs_aCoef_le π hπ0 hπ1 C f f' f'' hF)
  set N : U → ℝ := fun k => ((G.N k).card : ℝ) with hN
  have hS1 := sum_le_of_sum_pow_four_le N C' ρ hC' hρ.le h3a
  have hS2 := sum_sq_le_of_sum_pow_four_le N C' ρ hC' h3a
  have heq : n * (4 / n ^ 2 * ∑ k, ((A ^ 2 + 4 * W ^ 2 * C ^ 2) / δ + A ^ 2 * N k / δ ^ 2
        + 10 * W ^ 2 * C ^ 2 * N k ^ 2 / δ ^ 3))
      = 4 * ((A ^ 2 + 4 * W ^ 2 * C ^ 2) / δ + A ^ 2 * (∑ k, N k) / (n * δ ^ 2)
        + 10 * W ^ 2 * C ^ 2 * (∑ k, N k ^ 2) / (n * δ ^ 3)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← hndef, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum,
      ← Finset.mul_sum]
    field_simp
  have hrate := rem_rate n ρ c' (A ^ 2 + 4 * W ^ 2 * C ^ 2) (A ^ 2) (10 * W ^ 2 * C ^ 2)
    (∑ k, N k) (∑ k, N k ^ 2) (Real.sqrt (Real.sqrt C')) (Real.sqrt C') hn0 hρ hc'
    (sq_nonneg _) (by positivity) hS1 hS2
  calc n * (bern U π hπ0.le hπ1.le).E
        (fun z => remHT π hπ0.le hπ1.le G f (fun i w => f' i w π) z ^ 2)
      ≤ n * (4 / n ^ 2 * ∑ k, ((A ^ 2 + 4 * W ^ 2 * C ^ 2) / δ + A ^ 2 * N k / δ ^ 2
        + 10 * W ^ 2 * C ^ 2 * N k ^ 2 / δ ^ 3)) := mul_le_mul_of_nonneg_left hbound hn0.le
    _ = _ := heq
    _ ≤ 4 * (((A ^ 2 + 4 * W ^ 2 * C ^ 2) / c' + A ^ 2 * Real.sqrt (Real.sqrt C') / c' ^ 2
          + 10 * W ^ 2 * C ^ 2 * Real.sqrt C' / c' ^ 3) / (n * ρ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        simpa [hδdef] using hrate
    _ = _ := by ring

/-- **The Lyapunov rate.** Under the hypotheses of `n_E_remHT_sq_le`,
[`(1/n²) ∑ᵢ ψᵢ⁴ ≤ (8 (C W)⁴ + 128 C⁴ C′/c′⁴)/n`](goal). -/
theorem sum_psi_four_le (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) (G : Graph U)
    (f f' f'' : U → Bool → ℝ → ℝ) (C : ℝ)
    (hF : ∀ i w, ClassF C (f i w) (f' i w) (f'' i w)) (ρ C' c' : ℝ) (hρ : 0 < ρ)
    (hc' : 0 < c') (hn : 0 < Fintype.card U)
    (h3a : ∑ i, ((G.N i).card : ℝ) ^ 4 ≤ C' * (Fintype.card U : ℝ) ^ 5 * ρ ^ 4)
    (h3b : ∀ i, c' * (Fintype.card U : ℝ) * ρ ≤ ((G.N i).card : ℝ)) :
    (1 / (Fintype.card U : ℝ) ^ 2) * ∑ i, psi G f (fun i w => f' i w π) π i ^ 4
      ≤ (8 * (C * (1 / π + 1 / (1 - π))) ^ 4 + 128 * C ^ 4 * C' / c' ^ 4)
        / (Fintype.card U : ℝ) := by
  set n : ℝ := (Fintype.card U : ℝ) with hndef
  have hn0 : 0 < n := Nat.cast_pos.mpr hn
  set a := C * (1 / π + 1 / (1 - π)) with ha
  set δ := c' * n * ρ with hδdef
  have hδ : 0 < δ := by positivity
  have hpt : ∀ i, psi G f (fun i w => f' i w π) π i ^ 4
      ≤ 8 * (a ^ 4 + 16 * C ^ 4 * ((G.N i).card : ℝ) ^ 4 / δ ^ 4) := by
    intro i
    have h := abs_psi_le π hπ0 hπ1 C G f f' f'' hF hδ h3b i
    have h0 : 0 ≤ |psi G f (fun i w => f' i w π) π i| := abs_nonneg _
    calc psi G f (fun i w => f' i w π) π i ^ 4 = |psi G f (fun i w => f' i w π) π i| ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
      _ ≤ (a + 2 * C * ((G.N i).card : ℝ) / δ) ^ 4 := pow_le_pow_left₀ h0 h 4
      _ ≤ 8 * (a ^ 4 + (2 * C * ((G.N i).card : ℝ) / δ) ^ 4) := add_pow_four_le _ _
      _ = _ := by ring
  have hsum : ∑ i, psi G f (fun i w => f' i w π) π i ^ 4
      ≤ 8 * (n * a ^ 4 + 16 * C ^ 4 * (∑ i, ((G.N i).card : ℝ) ^ 4) / δ ^ 4) := by
    refine (Finset.sum_le_sum fun i _ => hpt i).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum]
  have hC4 : 0 ≤ 16 * C ^ 4 := by positivity
  have h4 : 16 * C ^ 4 * (∑ i, ((G.N i).card : ℝ) ^ 4) / δ ^ 4
      ≤ 16 * C ^ 4 * (C' * n ^ 5 * ρ ^ 4) / δ ^ 4 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3a hC4) (by positivity)
  calc (1 / n ^ 2) * ∑ i, psi G f (fun i w => f' i w π) π i ^ 4
      ≤ (1 / n ^ 2) * (8 * (n * a ^ 4 + 16 * C ^ 4 * (C' * n ^ 5 * ρ ^ 4) / δ ^ 4)) := by
        refine mul_le_mul_of_nonneg_left (hsum.trans ?_) (by positivity)
        linarith
    _ = (8 * a ^ 4 + 128 * C ^ 4 * C' / c' ^ 4) / n := by
        rw [hδdef]
        field_simp
        ring

/-! ### Theorem 1 for HT -/

/-- **Theorem 1 (HT), with the limiting variance as a hypothesis.** Fix [`π ∈ (0, 1)`](hyp:hπ0,hπ1)
and a deterministic sequence of populations: [graphs `Gₙ` on `n` units](hyp:G) and [outcome
functions in `ℱ`](hyp:hF) with [`C ≥ 0`](hyp:hC). Suppose [`n ρₙ → ∞` with `ρₙ > 0`](hyp:hρ,hnρ)
(Condition 1(a)), [eventually `∑ᵢ degᵢ⁴ ≤ C′ n⁵ ρₙ⁴`](hyp:hC',h3a) (Condition 3(a)) and
[`minᵢ degᵢ ≥ c′ n ρₙ`](hyp:hc',h3b) (Condition 3(b)), and that [the variance of the linear term
converges, `π(1 − π)(1/n) ∑ᵢ ψᵢ(Gₙ, vₙ)² → V`](hyp:hvar). Then, under Bernoulli(`π`) assignment
only, [`√n (τ̂_HT − τ̄) → N(0, V)` in distribution](goal) ([`Z ∼ N(0, V)`](hyp:hZ)). -/
theorem tendstoInDistribution_htPW_of_var (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1)
    (G : ∀ n, Graph (Fin n)) (f f' f'' : ∀ n, Fin n → Bool → ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ n i w, ClassF C (f n i w) (f' n i w) (f'' n i w))
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n) (hnρ : Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop atTop)
    (C' c' : ℝ) (hC' : 0 ≤ C') (hc' : 0 < c')
    (h3a : ∀ᶠ n : ℕ in atTop, ∑ i, (((G n).N i).card : ℝ) ^ 4 ≤ C' * (n : ℝ) ^ 5 * ρ n ^ 4)
    (h3b : ∀ᶠ n : ℕ in atTop, ∀ i, c' * (n : ℝ) * ρ n ≤ (((G n).N i).card : ℝ))
    (V : ℝ≥0)
    (hvar : Tendsto (fun n : ℕ => π * (1 - π) *
      ((1 / (n : ℝ)) * ∑ i, psi (G n) (f n) (fun i w => f' n i w π) π i ^ 2)) atTop (𝓝 (V : ℝ)))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 V) P') :
    TendstoInDistribution (fun (n : ℕ) z => Real.sqrt (n : ℝ) *
        (htPW π (share (G n)) (f n) z - adePW (bern (Fin n) π hπ0.le hπ1.le) (share (G n)) (f n)))
      atTop Z (fun n => (bern (Fin n) π hπ0.le hπ1.le).toMeasure) P' := by
  have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) * ρ n)) atTop (𝓝 0) :=
    hnρ.inv_tendsto_atTop.congr fun n => by simp only [Pi.inv_apply, one_div]
  have hinvn : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  refine tendstoInDistribution_of_linear π hπ0 hπ1 _ (fun n => psi (G n) (f n)
    (fun i w => f' n i w π) π) V ?_ hvar ?_ hZ
  · set M := 4 * (((C * (1 / π + 1 / (1 - π))) ^ 2 + 4 * (1 / π + 1 / (1 - π)) ^ 2 * C ^ 2) / c'
          + (C * (1 / π + 1 / (1 - π))) ^ 2 * Real.sqrt (Real.sqrt C') / c' ^ 2
          + 10 * (1 / π + 1 / (1 - π)) ^ 2 * C ^ 2 * Real.sqrt C' / c' ^ 3)
    have hlim : Tendsto (fun n : ℕ => M * (1 / ((n : ℝ) * ρ n))) atTop (𝓝 0) := by
      simpa using hinv.const_mul M
    refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (Nat.cast_nonneg _)
      (FiniteDesign.E_nonneg _ fun _ => sq_nonneg _)) ?_ hlim
    filter_upwards [h3a, h3b, eventually_ge_atTop 1] with n ha hb hn1
    have hn : 0 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
    have h := n_E_remHT_sq_le π hπ0 hπ1 (G n) (f n) (f' n) (f'' n) C hC (hF n) (ρ n) C' c'
      (hρ n) hC' hc' hn (by simpa using ha) (by simpa using hb)
    simp only [Fintype.card_fin] at h
    refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
    · rfl
    · ring
  · set M := 8 * (C * (1 / π + 1 / (1 - π))) ^ 4 + 128 * C ^ 4 * C' / c' ^ 4
    have hlim : Tendsto (fun n : ℕ => M * (1 / (n : ℝ))) atTop (𝓝 0) := by
      simpa using hinvn.const_mul M
    refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => by positivity)) ?_ hlim
    filter_upwards [h3a, h3b, eventually_ge_atTop 1] with n ha hb hn1
    have hn : 0 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
    have h := sum_psi_four_le π hπ0 hπ1 (G n) (f n) (f' n) (f'' n) C (hF n) (ρ n) C' c'
      (hρ n) hc' hn (by simpa using ha) (by simpa using hb)
    simp only [Fintype.card_fin] at h
    exact h.trans (le_of_eq (by ring))

end ExperimentLib.Statistics.DesignBased.AnonymousInterference
