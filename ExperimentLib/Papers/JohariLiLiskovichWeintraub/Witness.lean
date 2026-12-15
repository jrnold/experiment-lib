module

/-
Vacuity checks for `ExperimentLib.Papers.JohariLiLiskovichWeintraub.TwoSided`: the
homogeneous market of Section 6.1.3 (one customer type, one listing type) with
`ε = α = v = α̃ = ρ = ν = φ = 1` and treated utility `ṽ = 2`, a positive intervention. Every main
theorem applies with each hypothesis discharged, along the demand-constrained sequence
`λₙ = 1, τₙ = n + 1` and the supply-constrained sequence `λₙ = n + 1, τₙ = 1`. The LR bias in the
demand limit and the CR bias in the supply limit are computed exactly: `7/30` and `2/3` at
`aL = aC = 1/2`.
-/
public import ExperimentLib.Papers.JohariLiLiskovichWeintraub.TwoSided
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.NormNum

open Finset Filter Topology

@[expose] public section

namespace ExperimentLib.JohariLiLiskovichWeintraub.Witness

open Market

/-- The homogeneous market with `ṽ = 2`. -/
def wM : Market Unit Unit where
  φ _ := 1
  ε _ := 1
  α _ _ := 1
  v _ _ := 1
  αt _ _ := 1
  vt _ _ := 2
  ρ _ := 1
  ν _ := 1

theorem wM_valid : wM.Valid where
  φ_pos _ := one_pos
  ε_pos _ := one_pos
  α_pos _ _ := one_pos
  v_pos _ _ := one_pos
  αt_pos _ _ := one_pos
  vt_pos _ _ := two_pos
  ρ_pos _ := one_pos
  ν_pos _ := one_pos

theorem wM_positive : wM.Positive := by
  intro γ θ; simp [Market.w, Market.wt, wM]

theorem half_mem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

/-- Demand-constrained sequence: `λₙ = 1`, `τₙ = n + 1`. -/
noncomputable def lamD (_ : ℕ) : ℝ := 1
/-- Demand-constrained sequence: `τₙ = n + 1`. -/
noncomputable def tauD (n : ℕ) : ℝ := n + 1
/-- Supply-constrained sequence: `λₙ = n + 1`. -/
noncomputable def lamS (n : ℕ) : ℝ := n + 1
/-- Supply-constrained sequence: `τₙ = 1`. -/
noncomputable def tauS (_ : ℕ) : ℝ := 1

theorem lamD_pos (n : ℕ) : 0 < lamD n := one_pos
theorem tauD_pos (n : ℕ) : 0 < tauD n := by unfold tauD; positivity
theorem lamS_pos (n : ℕ) : 0 < lamS n := by unfold lamS; positivity
theorem tauS_pos (n : ℕ) : 0 < tauS n := one_pos

theorem kappaD : Tendsto (fun n => lamD n / tauD n) atTop (𝓝 0) := by
  simpa [lamD, tauD] using
    (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))

theorem kappaS : Tendsto (fun n => lamS n / tauS n) atTop atTop := by
  simpa [lamS, tauS] using tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))

/-- Theorem 1 is not vacuous: at `κ = 1` with `aC = aL = 1/2`, the treated listings' steady state
is strictly inside `(0, ρ)`. -/
theorem witness_steady_interior :
    0 < (wM.tsr (1 / 2) (1 / 2)).steady 1 ((), true) ∧
      (wM.tsr (1 / 2) (1 / 2)).steady 1 ((), true) < (wM.tsr (1 / 2) (1 / 2)).ρ ((), true) := by
  refine Prim.steady_mem_Ioo (tsr_valid wM_valid (Set.Ioo_subset_Icc_self half_mem)
    (Set.Ioo_subset_Icc_self half_mem)) one_pos ?_ ?_
  · simp [tsr, wM]
  · simp [tsr, wM, Market.w, Market.wt, Fintype.sum_prod_type]; norm_num

/-- The steady state of Theorem 1 is unique. -/
theorem witness_steady_unique {s : Unit × Bool → ℝ}
    (hs : (wM.tsr (1 / 2) (1 / 2)).IsSteady 1 s) : (wM.tsr (1 / 2) (1 / 2)).steady 1 = s :=
  Prim.steady_eq (tsr_valid wM_valid (Set.Ioo_subset_Icc_self half_mem)
    (Set.Ioo_subset_Icc_self half_mem)) zero_le_one hs

/-- Prop. 2 applies. -/
theorem witness_tendsto_Q_div_lam (i j : Bool) :
    Tendsto (fun n => wM.Q (lamD n) (tauD n) (1 / 2) (1 / 2) i j / lamD n) atTop
      (𝓝 (wM.qD (1 / 2) (1 / 2) i j)) :=
  tendsto_Q_div_lam wM_valid (Set.Ioo_subset_Icc_self half_mem)
    (Set.Ioo_subset_Icc_self half_mem) lamD_pos tauD_pos kappaD i j

/-- Prop. 3 applies. -/
theorem witness_tendsto_Q_div_tau (i j : Bool) :
    Tendsto (fun n => wM.Q (lamS n) (tauS n) (1 / 2) (1 / 2) i j / tauS n) atTop
      (𝓝 (wM.qS (1 / 2) (1 / 2) i j)) :=
  tendsto_Q_div_tau wM_valid (Set.Ioo_subset_Icc_self half_mem)
    (Set.Ioo_subset_Icc_self half_mem) kappaS i j

/-- Theorem 3 (CR) applies. -/
theorem witness_cr_unbiased_demand :
    Tendsto (fun n => wM.crEst (lamD n) (tauD n) (1 / 2) / lamD n -
      wM.gte (lamD n) (tauD n) / lamD n) atTop (𝓝 0) :=
  cr_unbiased_demand wM_valid half_mem lamD_pos tauD_pos kappaD

/-- The demand-limit LR bias at `aL = 1/2` is `7/30`. -/
theorem lrBiasDemand_value : wM.lrBiasDemand (1 / 2) = 7 / 30 := by
  simp [lrBiasDemand, qD_true, qD_false, Market.W, Market.Wt, Market.Dm, Market.w, Market.wt,
    wM]
  norm_num

/-- Theorem 3 (LR) applies, with nonzero limiting bias `7/30`. -/
theorem witness_lr_biased_demand :
    Tendsto (fun n => wM.lrEst (lamD n) (tauD n) (1 / 2) / lamD n -
      wM.gte (lamD n) (tauD n) / lamD n) atTop (𝓝 (7 / 30)) := by
  rw [← lrBiasDemand_value]
  exact tendsto_lr_bias_demand wM_valid (Set.Ioo_subset_Icc_self half_mem) lamD_pos tauD_pos
    kappaD

/-- Prop. 4.1 applies. -/
theorem witness_lrBiasDemand_pos : 0 < wM.lrBiasDemand (1 / 2) :=
  lrBiasDemand_pos wM_valid wM_positive half_mem

/-- Theorem 3 (LR, existence form) applies. -/
theorem witness_lr_biased_demand' :
    ∃ β > 0, Tendsto (fun n => wM.lrEst (lamD n) (tauD n) (1 / 2) / lamD n -
      wM.gte (lamD n) (tauD n) / lamD n) atTop (𝓝 β) :=
  lr_biased_demand wM_valid wM_positive half_mem lamD_pos tauD_pos kappaD

/-- Theorem 4 (GTE and LR) applies. -/
theorem witness_lr_unbiased_supply :
    Tendsto (fun n => wM.lrEst (lamS n) (tauS n) (1 / 2) / tauS n -
      wM.gte (lamS n) (tauS n) / tauS n) atTop (𝓝 0) :=
  lr_unbiased_supply wM_valid half_mem kappaS

/-- The supply-limit CR bias at `aC = 1/2` is `2/3`. -/
theorem crBiasSupply_value : wM.crBiasSupply (1 / 2) = 2 / 3 := by
  rw [crBiasSupply, qS_true, qS_true, qS_true, qS_false wM_valid]
  simp [Market.Gm, Market.Gc, Market.Gt, Market.w,
    Market.wt, wM]
  norm_num

/-- Theorem 4 (CR) applies, with nonzero limiting bias `2/3`. -/
theorem witness_cr_biased_supply :
    Tendsto (fun n => wM.crEst (lamS n) (tauS n) (1 / 2) / tauS n -
      wM.gte (lamS n) (tauS n) / tauS n) atTop (𝓝 (2 / 3)) := by
  rw [← crBiasSupply_value]
  exact tendsto_cr_bias_supply wM_valid (Set.Ioo_subset_Icc_self half_mem) kappaS

/-- Prop. 4.2 and Theorem 4 (CR, existence form) apply. -/
theorem witness_cr_biased_supply' :
    ∃ β > 0, Tendsto (fun n => wM.crEst (lamS n) (tauS n) (1 / 2) / tauS n -
      wM.gte (lamS n) (tauS n) / tauS n) atTop (𝓝 β) :=
  cr_biased_supply wM_valid wM_positive half_mem kappaS

/-- Corollary 1 (demand side) applies. -/
theorem witness_tsrn_demand :
    Tendsto (fun n => wM.tsrnEst (lamD n) (tauD n) (designC (1 / 2) (lamD n / tauD n))
      (designL (1 / 2) (lamD n / tauD n)) / lamD n - wM.gte (lamD n) (tauD n) / lamD n) atTop
      (𝓝 0) :=
  tsrn_unbiased_demand wM_valid half_mem (Set.Ioo_subset_Icc_self half_mem) lamD_pos tauD_pos
    kappaD

/-- Corollary 1 (supply side) applies. -/
theorem witness_tsrn_supply :
    Tendsto (fun n => wM.tsrnEst (lamS n) (tauS n) (designC (1 / 2) (lamS n / tauS n))
      (designL (1 / 2) (lamS n / tauS n)) / tauS n - wM.gte (lamS n) (tauS n) / tauS n) atTop
      (𝓝 0) :=
  tsrn_unbiased_supply wM_valid (Set.Ioo_subset_Icc_self half_mem) half_mem lamS_pos tauS_pos
    kappaS

/-- The interpolation identity at `aL = 1` applies. -/
theorem witness_tsrn_cr : wM.tsrnEst 1 1 (1 / 2) 1 = wM.crEst 1 1 (1 / 2) :=
  tsrnEst_one_right wM_valid (by norm_num) (Set.Ioo_subset_Icc_self half_mem)

end ExperimentLib.JohariLiLiskovichWeintraub.Witness

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.JohariLiLiskovichWeintraub.Witness

@[deprecated (since := "2026-12-13")] alias witness_prop2 := witness_tendsto_Q_div_lam
@[deprecated (since := "2026-12-13")] alias witness_prop3 := witness_tendsto_Q_div_tau

end ExperimentLib.JohariLiLiskovichWeintraub.Witness
