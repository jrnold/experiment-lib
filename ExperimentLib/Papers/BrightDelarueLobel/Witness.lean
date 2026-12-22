module

/-
Witnesses for `ExperimentLib.BrightDelarueLobel` on a one-type market with contention:
one demand type, one path and one supply resource with capacity `κ`, `A = 1` and value `ν = 1`, so
`Φ(d) = min(d, κ)` for `d ≥ 0` (`toy_phi`, from a feasible flow and a dual certificate).

* `exists_bias_sp_gt_bias_rct` (Proposition 7): for every `ρ ∈ (0, 1)` with `ρ ≠ 1/2` there is an
  instance with `Bias_SP > Bias_RCT`: `κ = 1/2` with `λ = 0`, `β = 1` if `ρ > 1/2`, and `λ = 1`,
  `β = −1` if `ρ < 1/2`. Primal and dual solutions at the experiment state are unique.
* `witness_bias_sp_gt_bias_rct` (the paper's example for Proposition 7): `κ = 5/8`,
  `λ = 0`, `β = 1`, `ρ = 3/4`. Every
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
* `witness_bias_sp_of_cond` and `witness_bias_sp_of_cond'`: capacity binds at every `η`, so
  conditions (19) and (20), and the mirror of (19), hold with `Bias_SP = 0 < Bias_RCT`.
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

/-- **The paper's example for Proposition 7.** In the one-type market with `κ = 5/8`,
`λ = 0`, `β = 1` and `ρ = 3/4`,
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

/-- **Uniqueness under scarcity.** If [`κ > 0`](hyp:h0) and [demand exceeds `κ`](hyp:hd), the
one-type market has [the unique optimal flow `κ` and the unique optimal dual `(0, 1)`](goal). -/
theorem toy_unique_of_lt {d : Unit → ℝ} (h0 : 0 < κ) (hd : κ < d ()) :
    (∀ y, (toy κ hκ).IsOptimal d y → y = fun _ => κ) ∧
      ∀ a b, (toy κ hκ).IsOptimalDual d a b → (a = fun _ => 0) ∧ b = fun _ => 1 := by
  have hd0 : 0 ≤ d () := (h0.trans hd).le
  constructor
  · rintro y ⟨-, hv⟩
    rw [toy_value, toy_phi hd0, min_eq_right hd.le] at hv
    exact funext fun u => by cases u; exact hv
  · rintro a b ⟨⟨ha, hb, hcov⟩, hv⟩
    have hcov' : 1 ≤ a () + b () := by simpa [toy] using hcov ()
    rw [toy_dualValue, toy_phi hd0, min_eq_right hd.le] at hv
    have ha0 : a () = 0 := by
      refine le_antisymm ?_ (ha ())
      by_contra hpos
      push Not at hpos
      nlinarith [mul_pos hpos (sub_pos.2 hd), mul_le_mul_of_nonneg_right hcov' h0.le]
    have hb1 : b () = 1 := by
      rw [ha0, zero_mul, zero_add] at hv
      exact mul_right_cancel₀ h0.ne' (hv.trans (one_mul κ).symm)
    exact ⟨funext fun u => by cases u; exact ha0, funext fun u => by cases u; exact hb1⟩

/-- **Proposition 7 at every asymmetric share.** For every [`ρ ∈ (0, 1)`](hyp:hρ) with
[`ρ ≠ 1/2`](hyp:hne) there is [a one-type market and rates `λ, λ + β ≥ 0` with sign-consistent
`β` and positive experiment demand, whose optimal primal and dual solutions at the experiment state
exist and are unique, with `Bias_RCT < Bias_SP`](goal). -/
theorem exists_bias_sp_gt_bias_rct {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hne : ρ ≠ 1 / 2) :
    ∃ (κ : ℝ) (hκ : 0 ≤ κ) (lam β y a b : Unit → ℝ),
      0 ≤ lam ∧ 0 ≤ lam + β ∧ (0 ≤ β ∨ β ≤ 0) ∧ (∀ i, 0 < (lam + ρ • β) i) ∧
      (toy κ hκ).IsOptimal (lam + ρ • β) y ∧ (toy κ hκ).IsOptimalDual (lam + ρ • β) a b ∧
      (∀ y', (toy κ hκ).IsOptimal (lam + ρ • β) y' → y' = y) ∧
      (∀ a' b', (toy κ hκ).IsOptimalDual (lam + ρ • β) a' b' → a' = a ∧ b' = b) ∧
      |(toy κ hκ).rct lam β ρ y - (toy κ hκ).delta lam β| <
        |sp a β - (toy κ hκ).delta lam β| := by
  obtain ⟨h0, h1⟩ := hρ
  have hk : (0 : ℝ) ≤ 1 / 2 := by norm_num
  rcases lt_or_gt_of_ne hne with h | h
  · have hd : (1 / 2 : ℝ) < ((fun _ : Unit => (1 : ℝ)) + ρ • fun _ : Unit => (-1 : ℝ)) () := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
    have hd0 := (hk.trans_lt hd).le
    obtain ⟨u1, u2⟩ := toy_unique_of_lt (hκ := hk) (by norm_num) hd
    refine ⟨1 / 2, hk, fun _ => 1, fun _ => -1, fun _ => 1 / 2, fun _ => 0, fun _ => 1,
      fun _ => by simp, fun _ => by simp, Or.inr fun _ => by simp,
      fun _ => hk.trans_lt hd, toy_isOptimal hd0 (min_eq_right hd.le).symm,
      toy_isOptimalDual hd0 le_rfl zero_le_one (by norm_num)
        (by rw [min_eq_right hd.le]; norm_num), u1, u2, ?_⟩
    have hΔ : (toy (1 / 2) hk).delta (fun _ => 1) (fun _ => -1) = -(1 / 2) := by
      simp only [delta]
      rw [toy_psi (by norm_num), toy_psi (by norm_num)]
      norm_num
    have hr : (1 : ℝ) / 2 / (1 + ρ * -1) * -1 - -(1 / 2) = -(ρ / (2 * (1 - ρ))) := by
      have : (1 : ℝ) - ρ ≠ 0 := by linarith
      rw [show (1 : ℝ) + ρ * -1 = 1 - ρ by ring]
      field_simp
      ring
    rw [toy_rct, toy_sp, hΔ, hr, abs_neg, abs_of_pos (by
      exact div_pos h0 (by linarith)), show (0 : ℝ) * -1 - -(1 / 2) = 1 / 2 by norm_num,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), div_lt_iff₀ (by linarith)]
    linarith
  · have hd : (1 / 2 : ℝ) < ((fun _ : Unit => (0 : ℝ)) + ρ • fun _ : Unit => (1 : ℝ)) () := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
    have hd0 := (hk.trans_lt hd).le
    obtain ⟨u1, u2⟩ := toy_unique_of_lt (hκ := hk) (by norm_num) hd
    refine ⟨1 / 2, hk, fun _ => 0, fun _ => 1, fun _ => 1 / 2, fun _ => 0, fun _ => 1,
      fun _ => by simp, fun _ => by simp, Or.inl fun _ => by simp,
      fun _ => hk.trans_lt hd, toy_isOptimal hd0 (min_eq_right hd.le).symm,
      toy_isOptimalDual hd0 le_rfl zero_le_one (by norm_num)
        (by rw [min_eq_right hd.le]; norm_num), u1, u2, ?_⟩
    have hΔ : (toy (1 / 2) hk).delta (fun _ => 0) (fun _ => 1) = 1 / 2 := by
      simp only [delta]
      rw [toy_psi (by norm_num), toy_psi (by norm_num)]
      norm_num
    have hr : (1 : ℝ) / 2 / (0 + ρ * 1) * 1 - 1 / 2 = (1 - ρ) / (2 * ρ) := by
      have : ρ ≠ 0 := h0.ne'
      rw [show (0 : ℝ) + ρ * 1 = ρ by ring]
      field_simp
    rw [toy_rct, toy_sp, hΔ, hr, abs_of_pos (div_pos (by linarith) (by linarith)),
      show (0 : ℝ) * 1 - 1 / 2 = -(1 / 2) by norm_num, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), div_lt_iff₀ (by linarith)]
    linarith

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

/-- **Conditions (19) and (20) can hold.** In the one-type market with `κ = 1/2`, `λ = β = 1` and
`ρ = 1/2`, capacity binds at every `η` and all demand duals are `0`, so [both conditions hold,
`Bias_SP = 0` and `Bias_RCT = 1/3`](goal). Both parts of Theorem 10 are applied. -/
theorem witness_bias_sp_of_cond :
    let M := toy (1 / 2) (by norm_num)
    let one : Unit → ℝ := fun _ => 1
    let zero : Unit → ℝ := fun _ => 0
    let y : Unit → ℝ := fun _ => 1 / 2
    sp zero one - sp zero one ≤ M.rct one one (1 / 2) y - sp zero one ∧
      |sp zero one - M.delta one one| ≤ |M.rct one one (1 / 2) y - M.delta one one| ∧
      |sp zero one - M.delta one one| = 0 ∧
      |M.rct one one (1 / 2) y - M.delta one one| = 1 / 3 := by
  intro M one zero y
  have hone : 0 ≤ one := fun _ => by simp [one]
  have hρ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h0 : M.IsOptimalDual one zero one :=
    toy_isOptimalDual (by simp [one]) le_rfl zero_le_one (by norm_num) (by simp [one]; norm_num)
  have h1 : M.IsOptimalDual (one + one) zero one :=
    toy_isOptimalDual (by simp [one]) le_rfl zero_le_one (by norm_num) (by simp [one]; norm_num)
  have hab : M.IsOptimalDual (one + (1 / 2 : ℝ) • one) zero one :=
    toy_isOptimalDual (by simp [one]; norm_num) le_rfl zero_le_one (by norm_num)
      (by simp [one])
  have hs : sp zero one = 0 := by simp only [zero, one]; rw [toy_sp]; norm_num
  have hr : M.rct one one (1 / 2) y = 1 / 3 := by
    simp only [M, one]; rw [toy_rct]; norm_num [y]
  have hΔ : M.delta one one = 0 := by
    simp only [delta, M, one]
    rw [toy_psi (by norm_num), toy_psi (by norm_num)]
    norm_num
  have h19 : sp zero one - sp zero one ≤ M.rct one one (1 / 2) y - sp zero one := by
    rw [hr, hs]; norm_num
  refine ⟨h19, bias_sp_le_bias_rct_of_cond hone (add_nonneg hone hone) hρ h0 h1 hab h19,
    bias_sp_eq_zero_of_cond hone (add_nonneg hone hone) hρ h0 h1 hab (sub_self _), ?_⟩
  rw [hr, hΔ]
  norm_num [abs_of_pos]

/-- **The mirrored condition can hold.** In the one-type market with `κ = 1/2`, `λ = 2`, `β = −1`
and `ρ = 1/2`, [the mirror of (19) holds, so `Bias_SP ≤ Bias_RCT`, and `Bias_RCT = 1/3`](goal). -/
theorem witness_bias_sp_of_cond' :
    let M := toy (1 / 2) (by norm_num)
    let lam : Unit → ℝ := fun _ => 2
    let β : Unit → ℝ := fun _ => -1
    let zero : Unit → ℝ := fun _ => 0
    let y : Unit → ℝ := fun _ => 1 / 2
    sp zero β - sp zero β ≤ sp zero β - M.rct lam β (1 / 2) y ∧
      |sp zero β - M.delta lam β| ≤ |M.rct lam β (1 / 2) y - M.delta lam β| ∧
      |M.rct lam β (1 / 2) y - M.delta lam β| = 1 / 3 := by
  intro M lam β zero y
  have hlam : 0 ≤ lam := fun _ => by simp [lam]
  have hlamβ : 0 ≤ lam + β := fun _ => by simp [lam, β]
  have h0 : M.IsOptimalDual lam zero (fun _ => 1) :=
    toy_isOptimalDual (by simp [lam]) le_rfl zero_le_one (by norm_num) (by simp [lam]; norm_num)
  have h1 : M.IsOptimalDual (lam + β) zero (fun _ => 1) :=
    toy_isOptimalDual (by simp [lam, β]) le_rfl zero_le_one (by norm_num)
      (by simp [lam, β]; norm_num)
  have hab : M.IsOptimalDual (lam + (1 / 2 : ℝ) • β) zero (fun _ => 1) :=
    toy_isOptimalDual (by simp [lam, β]; norm_num) le_rfl zero_le_one (by norm_num)
      (by simp [lam, β]; norm_num)
  have hs : sp zero β = 0 := by simp only [zero, β]; rw [toy_sp]; norm_num
  have hr : M.rct lam β (1 / 2) y = -(1 / 3) := by
    simp only [M, lam, β]; rw [toy_rct]; norm_num [y]
  have hΔ : M.delta lam β = 0 := by
    simp only [delta, M, lam, β]
    rw [toy_psi (by norm_num), toy_psi (by norm_num)]
    norm_num
  have h19 : sp zero β - sp zero β ≤ sp zero β - M.rct lam β (1 / 2) y := by
    rw [hr, hs]; norm_num
  refine ⟨h19, bias_sp_le_bias_rct_of_cond' hlam hlamβ ⟨by norm_num, by norm_num⟩ h0 h1 hab h19,
    ?_⟩
  rw [hr, hΔ]
  norm_num [abs_of_neg]

end ExperimentLib.BrightDelarueLobel.Witness

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.BrightDelarueLobel.Witness

@[deprecated (since := "2026-12-13")] alias witness_prop7 := witness_bias_sp_gt_bias_rct
@[deprecated (since := "2026-12-13")] alias witness_thm2_thm4 := witness_bias_sp_le_bias_rct
@[deprecated (since := "2026-12-13")] alias witness_thm8 := witness_integral_sp_eq_delta
@[deprecated (since := "2026-12-13")] alias witness_thm9 := witness_bias_spPlus_le_bias_rct
@[deprecated (since := "2026-12-13")] alias witness_thm10 := witness_bias_sp_le_sp_zero_sub_sp_one

end ExperimentLib.BrightDelarueLobel.Witness
