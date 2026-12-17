module

public import ExperimentLib.Papers.Leung2022.Leung

/-!
# Proposition 1 of Leung (2022), packaged

Leung (2022), Proposition 1: under the Cliff–Ord reduced form with spatial weights satisfying
`sup_i ∑_j |V_ij| ρ(i,j)^γ ≤ K` for some `γ > 2`, Assumption 3 holds with
`ψ(s) = c · min{s^{−γ}, 1}` for a constant `c ∈ (0, ∞)` that does not depend on `s`.

The paper's proof bounds the `s < 1` branch by `c₁ = 2 sup |Y|`, that is, it uses the bounded
outcomes of Assumption 1, which the proposition does not list. The Lean statement takes that
bound as the hypothesis `hY`.

## Main definitions

* `ExperimentLib.powerRate`: `ψ(s) = c · max(s, 1)^{−γ}`, equal to `c · min{s^{−γ}, 1}` for
  `s > 0` (`powerRate_eq_min`) and to `c` for `s ≤ 1`.

## Main results

* `ExperimentLib.cliffOrd_assumption3`: the packaged Proposition 1: `c > 0`, `ψ` is
  nonincreasing, `ψ(0) = c`, `∑ s ψ(s) < ∞`, and the interference inequality holds for every
  radius `s`.

## References

* [leung2022]
-/

@[expose] public section

open scoped BigOperators
open Finset

namespace ExperimentLib

variable {U : Type*} [Fintype U]

/-- The [power-law interference rate](goal) `ψ(s) = c · max(s, 1)^{−γ}` of Proposition 1. For
`s > 0` it equals Leung's `c · min{s^{−γ}, 1}`; writing it with `max` makes it equal to `c` at
`s = 0` (where `0^{−γ}` would be `0` in Lean) and on negative radii. -/
noncomputable def powerRate (c γ : ℝ) (s : ℝ) : ℝ := c * max s 1 ^ (-γ)

/-- For `s > 0`, `powerRate c γ s = c · min{s^{−γ}, 1}`, the paper's form. -/
theorem powerRate_eq_min {c γ s : ℝ} (hγ : 0 ≤ γ) (hs : 0 < s) :
    powerRate c γ s = c * min (s ^ (-γ)) 1 := by
  unfold powerRate
  rcases le_or_gt s 1 with h1 | h1
  · rw [max_eq_right h1, Real.one_rpow, min_eq_right]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs h1 (by linarith)
  · rw [max_eq_left h1.le, min_eq_left]
    exact Real.rpow_le_one_of_one_le_of_nonpos h1.le (by linarith)

/-- `powerRate c γ` is nonincreasing for `c ≥ 0` and `γ ≥ 0`. -/
theorem powerRate_antitone {c γ : ℝ} (hc : 0 ≤ c) (hγ : 0 ≤ γ) : Antitone (powerRate c γ) := by
  intro a b hab
  unfold powerRate
  refine mul_le_mul_of_nonneg_left ?_ hc
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (max_le_max hab le_rfl) (by linarith)

/-- `∑ s ψ(s) < ∞` for the power-law rate when `γ > 2`. -/
theorem summable_powerRate (c γ : ℝ) (hγ : 2 < γ) :
    Summable (fun s : ℕ => (s : ℝ) * powerRate c γ s) := by
  refine ((summable_rate γ hγ).mul_left c).congr fun s => ?_
  unfold powerRate
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    rw [max_eq_left this]; ring

/-- **Proposition 1 (Leung 2022), packaged.** Under the Cliff–Ord reduced form
`Yᵢ(d) = ∑ⱼ Vᵢⱼ (α + β dⱼ + εⱼ)` with [nonnegative distances](hyp:hρ), [an exponent
`γ > 2`](hyp:hγ), [spatial weights with `∑ⱼ |Vᵢⱼ| ρ(i,j)^γ ≤ K` for every unit](hyp:hK) (eq.
(coani)) and [outcomes bounded by `Ymax`](hyp:hY0,hY) (Assumption 1, used by the paper's
`s < 1` branch), the rate `ψ = powerRate c γ` with `c = max(2 Ymax, |β| K) + 1` satisfies
Assumption 3: `c > 0`, `ψ` is nonincreasing with `ψ(0) = c`, `∑ s ψ(s) < ∞`, and for every
radius `s`, assignments that agree on the units within `s` of `i` move `Yᵢ` by at most `ψ(s)`.
The constant depends only on `Ymax`, `β` and `K`, so it is uniform in `n` and `i`. -/
theorem cliffOrd_assumption3 (V : U → U → ℝ) (α β : ℝ) (ε : U → ℝ) (ρ : U → U → ℝ)
    (hρ : ∀ i j, 0 ≤ ρ i j) (γ : ℝ) (hγ : 2 < γ) (K : ℝ)
    (hK : ∀ i, ∑ j, |V i j| * ρ i j ^ γ ≤ K)
    (Ymax : ℝ) (hY0 : 0 ≤ Ymax) (hY : ∀ i d, |cliffOrd V α β ε i d| ≤ Ymax) :
    let c := max (2 * Ymax) (|β| * K) + 1
    0 < c ∧ Antitone (powerRate c γ) ∧ powerRate c γ 0 = c ∧
      Summable (fun s : ℕ => (s : ℝ) * powerRate c γ s) ∧
      ∀ (s : ℝ) (i : U) (d d' : U → Bool), (∀ j, ρ i j ≤ s → d j = d' j) →
        |cliffOrd V α β ε i d - cliffOrd V α β ε i d'| ≤ powerRate c γ s := by
  intro c
  have hc : 0 < c := by
    have := le_max_left (2 * Ymax) (|β| * K)
    simp only [c]; linarith
  refine ⟨hc, powerRate_antitone hc.le (by linarith), ?_, summable_powerRate c γ hγ, ?_⟩
  · simp [powerRate]
  intro s i d d' hd
  rcases lt_or_ge s 1 with hs | hs
  · -- `s < 1`: the bound `2 Ymax` from bounded outcomes
    have h2 : |cliffOrd V α β ε i d - cliffOrd V α β ε i d'| ≤ 2 * Ymax := by
      have := abs_sub (cliffOrd V α β ε i d) (cliffOrd V α β ε i d')
      linarith [hY i d, hY i d']
    unfold powerRate
    rw [max_eq_right hs.le, Real.one_rpow, mul_one]
    have := le_max_left (2 * Ymax) (|β| * K)
    simp only [c]; linarith
  · -- `s ≥ 1`: the tail bound `s^{−γ} |β| K`
    have hs0 : 0 < s := by linarith
    have h := interference_cliffOrd V α β ε ρ hρ γ (by linarith) s hs0 i d d' hd
    unfold powerRate
    rw [max_eq_left hs]
    have hpow : 0 ≤ s ^ (-γ) := Real.rpow_nonneg hs0.le _
    have hβK : |β| * ∑ j, |V i j| * ρ i j ^ γ ≤ c := by
      have := le_max_right (2 * Ymax) (|β| * K)
      have := mul_le_mul_of_nonneg_left (hK i) (abs_nonneg β)
      simp only [c]; linarith
    calc _ ≤ s ^ (-γ) * |β| * ∑ j, |V i j| * ρ i j ^ γ := h
      _ = s ^ (-γ) * (|β| * ∑ j, |V i j| * ρ i j ^ γ) := by ring
      _ ≤ s ^ (-γ) * c := mul_le_mul_of_nonneg_left hβK hpow
      _ = c * s ^ (-γ) := by ring

end ExperimentLib
