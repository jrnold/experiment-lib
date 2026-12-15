module

public import ExperimentLib.Core.Graph

/-!
# The independent-set design: setting

The setting of Cai, Zhang, and Airoldi (2023), Section 2. Units carry Boolean treatments; the
interference a unit receives is the proportion of its neighbors that are treated (Equation (1)),
and under Assumption 1 outcomes depend on the treatment vector only through the unit's own
treatment and that proportion. The units are split into an independent set `V_I` (no edges inside
it) and the auxiliary set `V_A`, its complement.

The design rests on one identity (Section 2.2): for a unit `i ∈ V_I`, every neighbor lies in
`V_A`, so `ρ_i = (Γ Z_A)_i` with `Γ_{ij} = d_i⁻¹ 1{(i, j) ∈ E}`, and `ρ_I` does not depend on
`Z_I`.

## Main definitions

* `treatInd`: the indicator `1{z = true}` as a real number.
* `rho`: the proportion of treated neighbors, Equation (1), with `0/0 = 0`.
* `IsIndep`: no two units of a set are neighbors.
* `gammaMat`: the interference matrix `Γ`, extended by zero outside `V_I × V_A`.
* `InterferenceOnProportion`: Assumption 1.

## Main results

* `rho_eq_sum_gammaMat`: `ρ_i = ∑_{j ∈ V_A} Γ_{ij} Z_j` for `i ∈ V_I` (Section 2.2).
* `rho_eq_of_eqOn_compl`: `ρ_i` for `i ∈ V_I` depends only on `Z_A`.
* `rho_eq_one_of_aux_true`, `rho_eq_zero_of_aux_false`: `Z_A = 1` and `Z_A = 0` give
  `ρ_I = 1` (for units with a neighbor) and `ρ_I = 0` (the remark after Equation (2)).
* `rho_eq_zero_of_isolated`: an isolated unit has `ρ_i = 0` whatever the assignment.
* `exists_factor_of_interferenceOnProportion`: under Assumption 1, `Y_i(z) = f_i(z_i, ρ_i)`.

## References

* [caizhangairoldi2023]
-/

@[expose] public section

open scoped BigOperators
open Finset

namespace ExperimentLib.CaiZhangAiroldi

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The [treatment indicator](goal) `1{b = true}` of [a Boolean treatment](hyp:b), as a real. -/
def treatInd (b : Bool) : ℝ := if b = true then 1 else 0

lemma treatInd_mem_Icc (b : Bool) : treatInd b ∈ Set.Icc (0 : ℝ) 1 := by
  cases b <;> simp [treatInd]

/-- Equation (1): the [proportion of treated neighbors](goal)
`ρ_i = |N_i|⁻¹ ∑_{j ∈ N_i} Z_j` of [unit `i`](hyp:i) in [a graph](hyp:G) under
[an assignment](hyp:z), with `0/0 = 0` for a unit without neighbors. -/
noncomputable def rho (G : Graph V) (z : V → Bool) (i : V) : ℝ :=
  (∑ j ∈ G.N i, treatInd (z j)) / ((G.N i).card : ℝ)

/-- [A set of units](hyp:VI) is [independent](goal) in [a graph](hyp:G): no two of its units are
neighbors. -/
def IsIndep (G : Graph V) (VI : Finset V) : Prop := ∀ i ∈ VI, ∀ j ∈ VI, j ∉ G.N i

/-- The [interference matrix](goal) `Γ_{ij} = d_i⁻¹ 1{(i, j) ∈ E}` between
[the independent set](hyp:VI) and its complement `V_A` in [a graph](hyp:G), set to zero when
`j ∈ V_I`. -/
noncomputable def gammaMat (G : Graph V) (VI : Finset V) (i j : V) : ℝ :=
  if j ∉ VI ∧ j ∈ G.N i then ((G.N i).card : ℝ)⁻¹ else 0

/-- Assumption 1 (interference on the proportion of treated neighbors): [the outcome
`Y_i(z)`](hyp:Y) of every unit is [the same under two assignments that give the unit the same
treatment and the same proportion of treated neighbors](goal) in [the graph](hyp:G). -/
def InterferenceOnProportion (G : Graph V) (Y : V → (V → Bool) → ℝ) : Prop :=
  ∀ i (z z' : V → Bool), z i = z' i → rho G z i = rho G z' i → Y i z = Y i z'

omit [Fintype V] in
/-- The proportion of treated neighbors lies in `[0, 1]`. -/
theorem rho_mem_Icc (G : Graph V) (z : V → Bool) (i : V) : rho G z i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold rho
  rcases (G.N i).eq_empty_or_nonempty with h | h
  · simp [h]
  have hc : (0 : ℝ) < (G.N i).card := by exact_mod_cast h.card_pos
  have hle : ∑ j ∈ G.N i, treatInd (z j) ≤ (G.N i).card := by
    calc ∑ j ∈ G.N i, treatInd (z j) ≤ ∑ _j ∈ G.N i, (1 : ℝ) :=
          sum_le_sum fun j _ => (treatInd_mem_Icc _).2
      _ = (G.N i).card := by simp
  exact ⟨div_nonneg (sum_nonneg fun j _ => (treatInd_mem_Icc _).1) hc.le,
    (div_le_one hc).2 hle⟩

/-- **Section 2.2, `ρ_I = Γ Z_A`.** For [a unit `i` of an independent set](hyp:hI,hi),
[`ρ_i = ∑_{j ∈ V_A} Γ_{ij} Z_j`](goal) under [any assignment](hyp:z). -/
theorem rho_eq_sum_gammaMat {G : Graph V} {VI : Finset V} (hI : IsIndep G VI) {i : V}
    (hi : i ∈ VI) (z : V → Bool) :
    rho G z i = ∑ j ∈ univ.filter (· ∉ VI), gammaMat G VI i j * treatInd (z j) := by
  have hsub : G.N i ⊆ univ.filter (· ∉ VI) := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and]
    intro hjI
    exact hI i hi j hjI hj
  rw [← sum_subset hsub]
  · rw [rho, sum_div]
    refine sum_congr rfl fun j hj => ?_
    have hjI : j ∉ VI := by simpa using hsub hj
    simp [gammaMat, hjI, hj, div_eq_inv_mul]
  · intro j _ hj
    simp [gammaMat, hj]

/-- Section 2.2: for [a unit `i` of an independent set](hyp:hI,hi), `ρ_i` is
[determined by the treatments `Z_A` of the auxiliary set](goal): [two assignments that agree off
`V_I`](hyp:h) give the same `ρ_i`. -/
theorem rho_eq_of_eqOn_compl {G : Graph V} {VI : Finset V} (hI : IsIndep G VI) {i : V}
    (hi : i ∈ VI) {z z' : V → Bool} (h : ∀ j, j ∉ VI → z j = z' j) :
    rho G z i = rho G z' i := by
  rw [rho_eq_sum_gammaMat hI hi, rho_eq_sum_gammaMat hI hi]
  refine sum_congr rfl fun j hj => ?_
  rw [h j (by simpa using hj)]

omit [Fintype V] in
/-- Remark after Equation (2), `ρ = 1`: if [every auxiliary unit is treated](hyp:hz), then
[every unit of the independent set with at least one neighbor](hyp:hI,hi,hd) has
[`ρ_i = 1`](goal). -/
theorem rho_eq_one_of_aux_true {G : Graph V} {VI : Finset V} (hI : IsIndep G VI) {i : V}
    (hi : i ∈ VI) (hd : (G.N i).Nonempty) {z : V → Bool} (hz : ∀ j, j ∉ VI → z j = true) :
    rho G z i = 1 := by
  have hc : ((G.N i).card : ℝ) ≠ 0 := by exact_mod_cast hd.card_pos.ne'
  unfold rho
  rw [div_eq_one_iff_eq hc]
  calc ∑ j ∈ G.N i, treatInd (z j) = ∑ _j ∈ G.N i, (1 : ℝ) := by
        refine sum_congr rfl fun j hj => ?_
        rw [hz j (fun hjI => hI i hi j hjI hj)]
        simp [treatInd]
    _ = (G.N i).card := by simp

/-- Remark after Equation (2), `ρ = 0`: if [no auxiliary unit is treated](hyp:hz), then
[every unit of the independent set](hyp:hI,hi) has [`ρ_i = 0`](goal). -/
theorem rho_eq_zero_of_aux_false {G : Graph V} {VI : Finset V} (hI : IsIndep G VI) {i : V}
    (hi : i ∈ VI) {z : V → Bool} (hz : ∀ j, j ∉ VI → z j = false) :
    rho G z i = 0 := by
  rw [rho_eq_sum_gammaMat hI hi]
  refine sum_eq_zero fun j hj => ?_
  rw [hz j (by simpa using hj)]
  simp [treatInd]

omit [Fintype V] in
/-- An [isolated unit](hyp:hd) has [`ρ_i = 0`](goal) under [every assignment](hyp:z), so the
claim `Z_A = 1 ⇒ ρ_I = 1` needs `d_i > 0`. -/
theorem rho_eq_zero_of_isolated (G : Graph V) {i : V} (hd : G.N i = ∅) (z : V → Bool) :
    rho G z i = 0 := by
  simp [rho, hd]

/-- Under [Assumption 1](hyp:hY), [each outcome is a function of the unit's own treatment and its
proportion of treated neighbors](goal): `Y_i(z) = f_i(z_i, ρ_i(z))`. -/
theorem exists_factor_of_interferenceOnProportion {G : Graph V} {Y : V → (V → Bool) → ℝ}
    (hY : InterferenceOnProportion G Y) :
    ∃ f : V → Bool → ℝ → ℝ, ∀ i z, Y i z = f i (z i) (rho G z i) := by
  classical
  refine ⟨fun i b r => if h : ∃ z : V → Bool, z i = b ∧ rho G z i = r then Y i h.choose else 0,
    fun i z => ?_⟩
  have h : ∃ z' : V → Bool, z' i = z i ∧ rho G z' i = rho G z i := ⟨z, rfl, rfl⟩
  simp only [h, dite_true]
  exact hY i z h.choose h.choose_spec.1.symm h.choose_spec.2.symm

end ExperimentLib.CaiZhangAiroldi
