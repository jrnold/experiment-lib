module

/-
Witnesses for `ExperimentLib.BrightDelarueLobel` on a one-type market with contention:
one demand type, one path and one supply resource with capacity `κ`, `A = 1` and value `ν = 1`, so
`Φ(d) = min(d, κ)` for `d ≥ 0` (`toy_phi`, from a feasible flow and a dual certificate).

* `witness_bias_sp_gt_bias_rct` (Proposition 7): `κ = 5/8`, `λ = 0`, `β = 1`, `ρ = 3/4`. Every
  optimal dual at the experiment state has `a = 0`, so `Δ̂_SP = 0`, and
  `Bias_SP = 5/8 > Bias_RCT = 5/24`.
* `witness_bias_sp_le_bias_rct`: `κ = 3/4`, `λ = 1/2`, `β = 1`, `ρ = 1/2`. Every hypothesis of
  Theorem 2 and Theorem 4 is discharged; `Δ = 1/4`, `Δ̂_RCT = 3/4`, `Δ̂_SP = 0`, so
  `Bias_SP = 1/4 < Bias_RCT = 1/2`.
* `witness_integral_sp_eq_delta`: `κ = 5/8`, `λ = 0`, `β = 1`, with the dual path `a^η = 1` for
  `η ≤ 5/8` and `0` after. Theorem 8 then gives `∫₀¹ a^η dη = 5/8`.
* `witness_bias_spPlus_le_bias_rct`: `κ = 5/8`, `λ = 1`, `β = −1` at `ρ = 3/4 > 1/2`, outside the
  paper's range for Theorem 9, with every hypothesis of `bias_spPlus_le_bias_rct` discharged.
* `witness_bias_sp_le_sp_zero_sub_sp_one`: `κ = 3/4`, `λ = 1/2`, `β = 1`, `ρ = 1/2`, with optimal
  duals at `0`, `ρ` and `1`: `Bias_SP = 1/4 ≤ (a⁰ − a¹) ⬝ β = 1`.
-/
public import ExperimentLib.Papers.BrightDelarueLobel.ShadowPrices

open Set ExperimentLib.BrightDelarueLobel ExperimentLib.BrightDelarueLobel.Market

@[expose] public section

namespace ExperimentLib.BrightDelarueLobel.Witness

/-- [The one-type market](goal): one path, one supply resource with [capacity `κ`](hyp:hκ),
`A = 1`, `ν = 1`. -/
def toy (κ : ℝ) (hκ : 0 ≤ κ) : Market Unit Unit Unit where
  ty := fun _ => ()
  A := fun _ _ => 1
  c := fun _ => κ
  ν := fun _ => 1
  A_nonneg := fun _ _ => zero_le_one
  c_nonneg := fun _ => hκ

variable {κ : ℝ} {hκ : 0 ≤ κ}

/-- [Feasibility in the one-type market](goal): `0 ≤ y ≤ min(d, κ)`. -/
theorem toy_feasible_iff {d y : Unit → ℝ} :
    (toy κ hκ).Feasible d y ↔ 0 ≤ y () ∧ y () ≤ d () ∧ y () ≤ κ := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0 (), by simpa [typeSum, toy] using h1 (), by simpa [load, toy] using h2 ()⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨fun u => by cases u; exact h0, fun u => by cases u; simpa [typeSum, toy] using h1,
      fun u => by cases u; simpa [load, toy] using h2⟩

/-- [The value of a flow is its size](goal). -/
theorem toy_value (y : Unit → ℝ) : (toy κ hκ).value y = y () := by simp [value, toy]

/-- [A dual pair with `a, b ≥ 0` and `a + b ≥ 1` is dual feasible](goal)
([`ha`](hyp:ha), [`hb`](hyp:hb), [`h`](hyp:h)). -/
theorem toy_dualFeasible {a : Unit → ℝ} {b : Unit → ℝ} (ha : 0 ≤ a ()) (hb : 0 ≤ b ())
    (h : 1 ≤ a () + b ()) : (toy κ hκ).DualFeasible a b :=
  ⟨fun u => by cases u; exact ha, fun u => by cases u; exact hb,
    fun u => by cases u; simpa [toy] using h⟩

/-- [The dual value is `a d + b κ`](goal). -/
theorem toy_dualValue (a b d : Unit → ℝ) :
    a ⬝ᵥ d + b ⬝ᵥ (toy κ hκ).c = a () * d () + b () * κ := by
  simp [dotProduct, toy]

/-- **The value function.** For [`d ≥ 0`](hyp:hd), [`Φ(d) = min(d, κ)`](goal). -/
theorem toy_phi {d : Unit → ℝ} (hd : 0 ≤ d ()) : (toy κ hκ).phi d = min (d ()) κ := by
  have hd' : 0 ≤ d := fun u => by cases u; simpa using hd
  apply le_antisymm
  · rcases le_total (d ()) κ with h | h
    · have := phi_le_dualValue (M := toy κ hκ) hd'
        (toy_dualFeasible (a := fun _ => 1) (b := fun _ => 0) zero_le_one le_rfl (by norm_num))
      rw [toy_dualValue] at this
      simpa [min_eq_left h] using this
    · have := phi_le_dualValue (M := toy κ hκ) hd'
        (toy_dualFeasible (a := fun _ => 0) (b := fun _ => 1) le_rfl zero_le_one (by norm_num))
      rw [toy_dualValue] at this
      simpa [min_eq_right h] using this
  · have := value_le_phi (M := toy κ hκ) (d := d) (y := fun _ => min (d ()) κ)
      (toy_feasible_iff.2 ⟨le_min hd hκ, min_le_left _ _, min_le_right _ _⟩)
    simpa [toy_value] using this

/-- [`Ψ(η) = min(l + η b, κ)`](goal) for constant `λ = l`, `β = b`, when
[`l + η b ≥ 0`](hyp:h). -/
theorem toy_psi {l b η : ℝ} (h : 0 ≤ l + η * b) :
    (toy κ hκ).psi (fun _ => l) (fun _ => b) η = min (l + η * b) κ := by
  show (toy κ hκ).phi ((fun _ => l) + η • fun _ => b) = _
  rw [toy_phi (by simpa using h)]
  simp

/-- [`Δ̂_RCT = y/(l + ρ b) · b`](goal) for constant `λ = l`, `β = b`. -/
theorem toy_rct (l b ρ : ℝ) (y : Unit → ℝ) :
    (toy κ hκ).rct (fun _ => l) (fun _ => b) ρ y = y () / (l + ρ * b) * b := by
  simp [rct, vbar, typeValue, dotProduct, toy]

/-- [`Δ̂_SP = a b`](goal) for constant prices and effect. -/
theorem toy_sp (a b : ℝ) : sp (fun _ : Unit => a) (fun _ => b) = a * b := by
  simp [sp, dotProduct]

/-- [`(a, b)` is an optimal dual at `d`](goal) when [`d ≥ 0`](hyp:hd), [`a, b ≥ 0`,
`a + b ≥ 1`](hyp:ha,hb,h) and [`a d + b κ = min(d, κ)`](hyp:hv). -/
theorem toy_isOptimalDual {d : Unit → ℝ} {a b : ℝ} (hd : 0 ≤ d ()) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : 1 ≤ a + b) (hv : a * d () + b * κ = min (d ()) κ) :
    (toy κ hκ).IsOptimalDual d (fun _ => a) (fun _ => b) :=
  ⟨toy_dualFeasible ha hb h, by rw [toy_dualValue, toy_phi hd]; exact hv⟩

/-- [`y` is optimal at `d`](goal) when [`d ≥ 0`](hyp:hd) and [`y = min(d, κ)`](hyp:hy). -/
theorem toy_isOptimal {d y : Unit → ℝ} (hd : 0 ≤ d ()) (hy : y () = min (d ()) κ) :
    (toy κ hκ).IsOptimal d y :=
  ⟨toy_feasible_iff.2 ⟨hy ▸ le_min hd hκ, hy ▸ min_le_left _ _, hy ▸ min_le_right _ _⟩,
    by rw [toy_value, toy_phi hd, hy]⟩

/-! ### Proposition 7 -/

/-- **Proposition 7.** In the one-type market with `κ = 5/8`, `λ = 0`, `β = 1` and `ρ = 3/4`,
[`y = 5/8` is optimal and `(a, b) = (0, 1)` is an optimal dual at the experiment state, every
optimal dual there has `Δ̂_SP = 0`, `Δ = 5/8`, `Δ̂_RCT = 5/6`, and
`Bias_SP = 5/8 > Bias_RCT = 5/24`](goal). -/
theorem witness_bias_sp_gt_bias_rct :
    let M := toy (5 / 8) (by norm_num)
    let lam : Unit → ℝ := fun _ => 0
    let β : Unit → ℝ := fun _ => 1
    M.IsOptimal (lam + (3 / 4 : ℝ) • β) (fun _ => 5 / 8) ∧
      M.IsOptimalDual (lam + (3 / 4 : ℝ) • β) (fun _ => 0) (fun _ => 1) ∧
      (∀ a b, M.IsOptimalDual (lam + (3 / 4 : ℝ) • β) a b → sp a β = 0) ∧
      M.delta lam β = 5 / 8 ∧ M.rct lam β (3 / 4) (fun _ => 5 / 8) = 5 / 6 ∧
      |sp (fun _ => 0) β - M.delta lam β| = 5 / 8 ∧
      |M.rct lam β (3 / 4) (fun _ => 5 / 8) - M.delta lam β| = 5 / 24 ∧
      |M.rct lam β (3 / 4) (fun _ => 5 / 8) - M.delta lam β| <
        |sp (fun _ => 0) β - M.delta lam β| := by
  intro M lam β
  have hΔ : M.delta lam β = 5 / 8 := by
    simp only [delta, M, lam, β]
    rw [toy_psi (by norm_num), toy_psi (by norm_num)]
    norm_num
  have hr : M.rct lam β (3 / 4) (fun _ => 5 / 8) = 5 / 6 := by
    simp only [M, lam, β]
    rw [toy_rct]
    norm_num
  have hs : sp (fun _ : Unit => (0 : ℝ)) β = 0 := by simp [β, toy_sp]
  refine ⟨toy_isOptimal (by simp [lam, β]; norm_num) (by simp [lam, β]; norm_num),
    toy_isOptimalDual (by simp [lam, β]; norm_num) le_rfl zero_le_one (by norm_num)
      (by simp [lam, β]; norm_num), ?_, hΔ, hr, ?_, ?_, ?_⟩
  · rintro a b ⟨⟨ha, hb, hcov⟩, hv⟩
    have hcov' : 1 ≤ a () + b () := by simpa [M, toy] using hcov ()
    rw [toy_dualValue, toy_phi (by simp [lam, β]; norm_num)] at hv
    simp only [lam, β, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hv
    have ha0 : a () = 0 := by
      have := ha (); have := hb (); norm_num at hv; nlinarith
    simp [sp, dotProduct, ha0]
  · rw [hs, hΔ]; norm_num [abs_of_neg]
  · rw [hr, hΔ]; norm_num [abs_of_pos]
  · rw [hs, hr, hΔ]; norm_num [abs_of_pos, abs_of_neg]

/-! ### Theorems 2 and 4 -/

/-- **Theorems 2 and 4 are not vacuous.** In the one-type market with `κ = 3/4`, `λ = 1/2`,
`β = 1` and `ρ = 1/2`, [every hypothesis of `abs_delta_le_abs_rct` and `bias_sp_le_bias_rct`
holds, and `Δ = 1/4`, `Δ̂_RCT = 3/4`, `Δ̂_SP = 0`, so `Bias_SP = 1/4 < Bias_RCT = 1/2`](goal). -/
theorem witness_bias_sp_le_bias_rct :
    let M := toy (3 / 4) (by norm_num)
    let lam : Unit → ℝ := fun _ => 1 / 2
    let β : Unit → ℝ := fun _ => 1
    let y : Unit → ℝ := fun _ => 3 / 4
    |M.delta lam β| ≤ |M.rct lam β (1 / 2) y| ∧
      |sp (fun _ => 0) β - M.delta lam β| ≤ |M.rct lam β (1 / 2) y - M.delta lam β| ∧
      M.delta lam β = 1 / 4 ∧ M.rct lam β (1 / 2) y = 3 / 4 ∧ sp (fun _ => 0) β = 0 ∧
      |sp (fun _ => 0) β - M.delta lam β| < |M.rct lam β (1 / 2) y - M.delta lam β| := by
  intro M lam β y
  have hlam : 0 ≤ lam := fun _ => by simp [lam]
  have hlamβ : 0 ≤ lam + β := fun _ => by simp [lam, β]; norm_num
  have hβ : 0 ≤ β := fun _ => by simp [β]
  have hd : 0 ≤ (lam + (1 / 2 : ℝ) • β) () := by simp [lam, β]
  have hy : M.IsOptimal (lam + (1 / 2 : ℝ) • β) y :=
    toy_isOptimal hd (by simp [y, lam, β]; norm_num)
  have hpos : ∀ i, 0 < (lam + (1 / 2 : ℝ) • β) i := fun _ => by simp [lam, β]
  have hab : M.IsOptimalDual (lam + (1 / 2 : ℝ) • β) (fun _ => 0) (fun _ => 1) :=
    toy_isOptimalDual hd le_rfl zero_le_one (by norm_num) (by simp [lam, β]; norm_num)
  have hΔ : M.delta lam β = 1 / 4 := by
    simp only [delta, M, lam, β]
    rw [toy_psi (by norm_num), toy_psi (by norm_num)]
    norm_num
  have hr : M.rct lam β (1 / 2) y = 3 / 4 := by
    simp only [M, lam, β]
    rw [toy_rct]
    norm_num [y]
  have hs : sp (fun _ : Unit => (0 : ℝ)) β = 0 := by simp [β, toy_sp]
  refine ⟨abs_delta_le_abs_rct hlam hlamβ (Or.inl hβ) ⟨by norm_num, by norm_num⟩ hy hpos,
    bias_sp_le_bias_rct hlam hlamβ (Or.inl hβ) hy hpos hab, hΔ, hr, hs, ?_⟩
  rw [hs, hr, hΔ]
  norm_num [abs_of_pos, abs_of_neg]

/-! ### Theorem 8 -/

/-- **Theorem 8 is not vacuous.** In the one-type market with `κ = 5/8`, `λ = 0` and `β = 1`,
[the dual path `a^η = 1` for `η ≤ 5/8` and `0` after, `b^η = 1 − a^η`, is optimal at every
`η ∈ [0, 1]`, so `∫₀¹ a^η dη = Δ = 5/8`](goal). -/
theorem witness_integral_sp_eq_delta :
    ∫ η in (0 : ℝ)..1, sp (fun _ : Unit => if η ≤ 5 / 8 then (1 : ℝ) else 0) (fun _ => 1) =
      5 / 8 := by
  set M := toy (5 / 8) (by norm_num)
  have h : ∀ η ∈ Icc (0 : ℝ) 1,
      M.IsOptimalDual ((fun _ : Unit => (0 : ℝ)) + η • fun _ : Unit => (1 : ℝ))
        (fun _ => if η ≤ 5 / 8 then (1 : ℝ) else 0)
        (fun _ => 1 - if η ≤ 5 / 8 then (1 : ℝ) else 0) := by
    intro η hη
    have hd : 0 ≤ ((fun _ : Unit => (0 : ℝ)) + η • fun _ : Unit => (1 : ℝ)) () := by
      simp [hη.1]
    by_cases hc : η ≤ 5 / 8
    · simp only [hc, ite_true, sub_self]
      exact toy_isOptimalDual hd zero_le_one le_rfl (by norm_num) (by simp [min_eq_left hc])
    · simp only [hc, ite_false, sub_zero]
      push Not at hc
      exact toy_isOptimalDual hd le_rfl zero_le_one (by norm_num)
        (by simp [min_eq_right hc.le])
  have := delta_eq_integral_sp (M := M) (lam := fun _ : Unit => (0 : ℝ))
    (β := fun _ : Unit => (1 : ℝ)) (fun _ => le_rfl) (fun _ => by simp) h
  rw [← this]
  simp only [delta, M]
  rw [toy_psi (by norm_num), toy_psi (by norm_num)]
  norm_num

/-! ### Theorem 9 -/

/-- **Theorem 9 beyond `ρ < 1/2`.** In the one-type market with `κ = 5/8`, `λ = 1`, `β = −1` and
`ρ = 3/4`, [every hypothesis of `bias_spPlus_le_bias_rct` holds, so
`|Δ̂_SP+ − Δ| ≤ |Δ̂_RCT − Δ|`](goal). -/
theorem witness_bias_spPlus_le_bias_rct :
    let M := toy (5 / 8) (by norm_num)
    let lam : Unit → ℝ := fun _ => 1
    let β : Unit → ℝ := fun _ => -1
    |spPlus (3 / 4) (M.rct lam β (3 / 4) (fun _ => 1 / 4)) (sp (fun _ => 1) β) -
        M.delta lam β| ≤ |M.rct lam β (3 / 4) (fun _ => 1 / 4) - M.delta lam β| := by
  intro M lam β
  have hd : 0 ≤ (lam + (3 / 4 : ℝ) • β) () := by simp [lam, β]; norm_num
  exact bias_spPlus_le_bias_rct (fun _ => by simp [lam]) (fun _ => by simp [lam, β])
    (fun _ => by simp [β]) ⟨by norm_num, by norm_num⟩
    (toy_isOptimal hd (by simp [lam, β]; norm_num))
    (fun _ => by simp [lam, β]; norm_num)
    (toy_isOptimalDual hd zero_le_one le_rfl (by norm_num) (by simp [lam, β]; norm_num))

/-! ### Theorem 10 -/

/-- **Theorem 10 is not vacuous.** In the one-type market with `κ = 3/4`, `λ = 1/2`, `β = 1` and
`ρ = 1/2`, with [optimal duals `a⁰ = 1` at `λ`, `a¹ = 0` at `λ + β` and `a = 0` at
`λ + β/2`, `Bias_SP ≤ (a⁰ − a¹) ⬝ β`](goal). -/
theorem witness_bias_sp_le_sp_zero_sub_sp_one :
    let M := toy (3 / 4) (by norm_num)
    let lam : Unit → ℝ := fun _ => 1 / 2
    let β : Unit → ℝ := fun _ => 1
    |sp (fun _ => 0) β - M.delta lam β| ≤ sp (fun _ => 1) β - sp (fun _ => 0) β := by
  intro M lam β
  have hlam : 0 ≤ lam := fun _ => by simp [lam]
  have hlamβ : 0 ≤ lam + β := fun _ => by simp [lam, β]; norm_num
  exact (bias_sp_le_sp_zero_sub_sp_one (ρ := 1 / 2) hlam hlamβ ⟨by norm_num, by norm_num⟩
    (a₀ := fun _ => 1) (a₁ := fun _ => 0) (a := fun _ => 0) (b₀ := fun _ => 0)
    (b₁ := fun _ => 1) (b := fun _ => 1)
    (toy_isOptimalDual (by simp [lam]) zero_le_one le_rfl (by norm_num) (by simp [lam]; norm_num))
    (toy_isOptimalDual (by simp [lam, β]; norm_num) le_rfl zero_le_one (by norm_num)
      (by simp [lam, β]; norm_num))
    (toy_isOptimalDual (by simp [lam, β]) le_rfl zero_le_one (by norm_num)
      (by simp [lam, β]; norm_num))).2.2

end ExperimentLib.BrightDelarueLobel.Witness

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.BrightDelarueLobel.Witness

@[deprecated (since := "2026-12-13")] alias witness_prop7 := witness_bias_sp_gt_bias_rct
@[deprecated (since := "2026-12-13")] alias witness_thm2_thm4 := witness_bias_sp_le_bias_rct
@[deprecated (since := "2026-12-13")] alias witness_thm8 := witness_integral_sp_eq_delta
@[deprecated (since := "2026-12-13")] alias witness_thm9 := witness_bias_spPlus_le_bias_rct
@[deprecated (since := "2026-12-13")] alias witness_thm10 := witness_bias_sp_le_sp_zero_sub_sp_one

end ExperimentLib.BrightDelarueLobel.Witness
