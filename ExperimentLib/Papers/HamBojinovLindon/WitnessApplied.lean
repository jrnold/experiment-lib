/-
Satisfiability witnesses for Ham, Lindon, Tingley and Bojinov (arXiv:2210.08639v4) that apply
each theorem to a concrete design, with every hypothesis discharged.

The designs are those of `Witness.lean` and `GammaCounterexamples.lean`: i.i.d. fair coins
`coinP` with the filtration `coinFilt`, the Bernoulli(1/2) design `coinDesign` with
deterministic outcomes `Y(1) ≡ 1`, `Y(0) ≡ 0` (`D₁₀`), and `mirrorDesign` (`Y(1) ≡ 1`,
`Y(0) ≡ −1`), which satisfies `Bounded 2`. The proxy outcomes of Section 5 are the constant
prediction `Ŷ ≡ 1/2`, bounded by `K ≡ 1/2`.
-/
module

public import ExperimentLib.Papers.HamBojinovLindon.GammaCounterexamples
public import ExperimentLib.Papers.HamBojinovLindon.Kummer

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace ExperimentLib
namespace HamBojinovLindon
namespace WitnessApplied

/-- The fair-coin design with `Y(1) ≡ 1` and `Y(0) ≡ 0`. -/
noncomputable abbrev D₁₀ : SeqDesign coinP coinFilt := coinDesign (fun _ => 1) (fun _ => 0)

/-- The constant proxy prediction `Ŷ ≡ 1/2`. -/
noncomputable abbrev proxy : ℕ → (ℕ → Bool) → ℝ := fun _ _ => 1 / 2

lemma proxy_le (n : ℕ) (ω : ℕ → Bool) : |proxy n ω| ≤ (fun _ : ℕ => (1 / 2 : ℝ)) n := by
  norm_num [proxy]

lemma proxy_meas (n : ℕ) : StronglyMeasurable[coinFilt n] (proxy n) := stronglyMeasurable_const

/-- Theorem 2.1 for the fair-coin design. -/
theorem condExp_tauHat_model (n : ℕ) : coinP[D₁₀.tauHat n | coinFilt n] =ᵐ[coinP] D₁₀.tau n :=
  D₁₀.condExp_tauHat n

/-- Theorem 3.2 (corrected) for the mirror design, with `δ = 1`, `m = 2` and `α = 1/2`. -/
theorem measure_exists_VFun_ge_or_neg_le_model :
    coinP {ω | ∃ n : ℕ, 0 < n ∧
      (2 / (1 / 2) ≤ VFun 1 2 (∑ j ∈ range n, mirrorDesign.tauHat j ω) (mirrorDesign.S n ω) n
          ((∑ j ∈ range n, mirrorDesign.tau j ω) / n) ∨
        2 / (1 / 2) ≤ VFun 1 2 (-∑ j ∈ range n, mirrorDesign.tauHat j ω) (mirrorDesign.S n ω) n
          (-((∑ j ∈ range n, mirrorDesign.tau j ω) / n)))} ≤ ENNReal.ofReal (1 / 2) :=
  SeqDesign.measure_exists_VFun_ge_or_neg_le one_pos two_pos mirrorDesign_bounded
    (by norm_num)

/-- Eq. (13) for the mirror design, with `m = 2` and `λ = 1/2`. -/
theorem fanProc_supermartingale_model :
    Supermartingale (mirrorDesign.fanProc 2 (1 / 2)) coinFilt coinP :=
  SeqDesign.fanProc_supermartingale two_pos mirrorDesign_bounded (by norm_num) (by norm_num)

/-- Theorem 3.2 (corrected, as an interval) for the mirror design, with `δ = 1`, `m = 2` and
`α = 1/2`. -/
theorem measure_gammaMix_interval_model :
    ENNReal.ofReal (1 - 1 / 2) ≤ coinP {ω | ∀ n : ℕ, 0 < n →
      sInf {c | VFun 1 2 (∑ j ∈ range n, mirrorDesign.tauHat j ω) (mirrorDesign.S n ω) n c <
          2 / (1 / 2)} ≤ (∑ j ∈ range n, mirrorDesign.tau j ω) / n ∧
        (∑ j ∈ range n, mirrorDesign.tau j ω) / n ≤
          -sInf {c | VFun 1 2 (-∑ j ∈ range n, mirrorDesign.tauHat j ω) (mirrorDesign.S n ω) n c <
            2 / (1 / 2)}} :=
  SeqDesign.measure_gammaMix_interval one_pos two_pos mirrorDesign_bounded (by norm_num)

/-- Eq. (9) for the fair-coin design and the proxy `Ŷ ≡ 1/2`. -/
theorem shift_tauHat_model (n : ℕ) (ω : ℕ → Bool) :
    (D₁₀.shift proxy (fun _ => 1 / 2) proxy_le proxy_meas).tauHat n ω =
      (if D₁₀.W n ω then 1 else 0) * (D₁₀.Yobs n ω - proxy n ω) / D₁₀.p n ω -
        (if D₁₀.W n ω then 0 else 1) * (D₁₀.Yobs n ω - proxy n ω) / (1 - D₁₀.p n ω) :=
  D₁₀.shift_tauHat proxy (fun _ => 1 / 2) proxy_le proxy_meas n ω

/-- Eq. (10) for the fair-coin design and the proxy `Ŷ ≡ 1/2`. -/
theorem shift_sigmaHatSq_model (n : ℕ) (ω : ℕ → Bool) :
    (D₁₀.shift proxy (fun _ => 1 / 2) proxy_le proxy_meas).sigmaHatSq n ω =
      (if D₁₀.W n ω then 1 else 0) * (D₁₀.Yobs n ω - proxy n ω) ^ 2 / D₁₀.p n ω ^ 2 +
        (if D₁₀.W n ω then 0 else 1) * (D₁₀.Yobs n ω - proxy n ω) ^ 2 / (1 - D₁₀.p n ω) ^ 2 :=
  D₁₀.shift_sigmaHatSq proxy (fun _ => 1 / 2) proxy_le proxy_meas n ω

/-- Eq. (12) for the fair-coin design and the proxy `Ŷ ≡ 1/2`. -/
theorem condVar_proxy_le_model (n : ℕ) :
    coinP[fun ω => ((D₁₀.shift proxy (fun _ => 1 / 2) proxy_le proxy_meas).tauHat n ω -
        D₁₀.tau n ω) ^ 2 | coinFilt n] ≤ᵐ[coinP]
      fun ω => (D₁₀.a n ω - proxy n ω) ^ 2 / D₁₀.p n ω +
        (D₁₀.b n ω - proxy n ω) ^ 2 / (1 - D₁₀.p n ω) :=
  D₁₀.condVar_proxy_le proxy (fun _ => 1 / 2) proxy_le proxy_meas n

end WitnessApplied
end HamBojinovLindon
end ExperimentLib
