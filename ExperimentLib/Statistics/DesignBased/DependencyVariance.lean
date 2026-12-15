module

public import ExperimentLib.Statistics.DesignBased.Variance

/-!
# The variance of a sum under a dependency neighbourhood

Bounds on `Var(∑ᵢ Xᵢ)` for summands whose covariances vanish outside a neighbourhood of each
index, under any finite design. They are the variance step of every dependency-graph argument
in the library: Chebyshev consistency, the variance lower bounds of the central limit theorems,
and the conservative variance estimators.

## Main results

* `Var_sum_eq_sum_Cov`: `Var(∑ Xᵢ) = ∑ᵢ ∑ⱼ Cov(Xᵢ, Xⱼ)`.
* `Var_sum_eq_sum_nbhd`: when `Cov(Xᵢ, Xⱼ) = 0` for `j ∉ Nᵢ`, the double sum runs over the
  neighbourhoods only.
* `Var_sum_le_sq_mul_sum_card`: for summands bounded by `b`, `Var(∑ Xᵢ) ≤ b² ∑ᵢ |Nᵢ|`.
* `Var_sum_le_sum_card_mul_Var`: for symmetric neighbourhoods, `Var(∑ Xᵢ) ≤ ∑ᵢ |Nᵢ| Var Xᵢ`.
* `Var_sum_le_sum_of_abs_Cov_le`: `|Cov(Xᵢ, Xⱼ)| ≤ bᵢⱼ ⇒ Var(∑ Xᵢ) ≤ ∑ᵢⱼ bᵢⱼ`.
* `Var_linear_comb_le_of_dep`: the weighted form `Var(∑ cₐ Xₐ) ≤ B ∑ₐ |cₐ| ∑_{b dep a} |c_b|`.
* `Cov_le_avg`, `abs_Cov_le_sq_of_abs_le`: `Cov(X, Y) ≤ (Var X + Var Y)/2`, and
  `|Cov(X, Y)| ≤ b²` for variables bounded by `b`.

## Implementation notes

Before this file (JRN-688) these were proved separately in `Papers/Ogburn/Dependence`
(`var_sum_eq_dep`, `var_sum_le_dep`), `Papers/WangSamiiChangAronow/Variance` (`Cov_le_avg`,
`var_sum_le_nbhd`), `Papers/WangJetsupphasuk/WangJetsupphasukHAC` (`Var_sum_eq`),
`Papers/Leung2022/LeungCLT` (`var_sum_le`), `Papers/JiangWang/JiangWangAlgorithm2`
(`var_sum_le_dep`) and `Core/Design/SaturationDesign` (`abs_Cov_le_sq`, and the row bound inside
`var_sum_le_of_local`). Those names are now deprecated aliases or short corollaries.
`NeymanJackknife.Var_sum_le_hStar` is a different bound (through the Hoeffding decomposition, with
the constant `h⋆`) and stays in its folder.
-/

@[expose] public section

open scoped BigOperators
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Statistics.DesignBased

variable {Ω ι : Type*} [Fintype Ω] (D : FiniteDesign Ω)

/-- For [any two statistics](hyp:X,Y) under [any design](hyp:D),
[`Cov(X, Y) ≤ (Var X + Var Y)/2`](goal). -/
theorem Cov_le_avg (X Y : Ω → ℝ) : D.Cov X Y ≤ (D.Var X + D.Var Y) / 2 := by
  unfold FiniteDesign.Cov FiniteDesign.Var
  have h : 0 ≤ D.E (fun z => (1 / 2) * ((X z - D.E X) ^ 2 + (Y z - D.E Y) ^ 2)
      - (X z - D.E X) * (Y z - D.E Y)) :=
    D.E_nonneg fun z => by nlinarith [sq_nonneg ((X z - D.E X) - (Y z - D.E Y))]
  rw [FiniteDesign.E_sub, FiniteDesign.E_const_mul, FiniteDesign.E_add] at h
  linarith

/-- For [two statistics bounded by `b`](hyp:hX,hY), [`|Cov(X, Y)| ≤ b²`](goal). -/
theorem abs_Cov_le_sq_of_abs_le (X Y : Ω → ℝ) (b : ℝ) (hX : ∀ ω, |X ω| ≤ b)
    (hY : ∀ ω, |Y ω| ≤ b) : |D.Cov X Y| ≤ b ^ 2 := by
  let _ : MeasurableSpace Ω := ⊤
  have : MeasurableSingletonClass Ω := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hb : 0 ≤ b := by
    rcases isEmpty_or_nonempty Ω with hΩ | hΩ
    · exact absurd D.p_sum (by simp)
    · obtain ⟨ω⟩ := hΩ
      exact (abs_nonneg _).trans (hX ω)
  refine (D.abs_Cov_le X Y).trans ?_
  have h1 : Real.sqrt (D.Var X) ≤ b :=
    Real.sqrt_le_iff.mpr ⟨hb, Var_le_sq_of_abs_le D X b hX⟩
  have h2 : Real.sqrt (D.Var Y) ≤ b :=
    Real.sqrt_le_iff.mpr ⟨hb, Var_le_sq_of_abs_le D Y b hY⟩
  calc Real.sqrt (D.Var X) * Real.sqrt (D.Var Y) ≤ b * b :=
        mul_le_mul h1 h2 (Real.sqrt_nonneg _) hb
    _ = b ^ 2 := by ring

variable [Fintype ι]

/-- [The variance of a sum is the sum of the covariances](goal), for [any design](hyp:D) and
[statistics](hyp:X). -/
theorem Var_sum_eq_sum_Cov (X : ι → Ω → ℝ) :
    D.Var (fun ω => ∑ i, X i ω) = ∑ i, ∑ j, D.Cov (X i) (X j) := by
  have h := D.Var_linear_comb Finset.univ (fun _ => 1) X
  simp only [one_mul] at h
  exact h

/-- **The variance is a sum over dependent pairs.** For [summands `Xᵢ`](hyp:X) and [candidate
neighbourhoods `Nᵢ`](hyp:N) such that [`Cov(Xᵢ, Xⱼ) = 0` whenever `j ∉ Nᵢ`](hyp:hcov),
[`Var(∑ Xᵢ) = ∑ᵢ ∑_{j ∈ Nᵢ} Cov(Xᵢ, Xⱼ)`](goal). -/
theorem Var_sum_eq_sum_nbhd (X : ι → Ω → ℝ) (N : ι → Finset ι)
    (hcov : ∀ i j, j ∉ N i → D.Cov (X i) (X j) = 0) :
    D.Var (fun ω => ∑ i, X i ω) = ∑ i, ∑ j ∈ N i, D.Cov (X i) (X j) := by
  rw [Var_sum_eq_sum_Cov]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hcov i j hj).symm

/-- For [summands bounded by `b`](hyp:hb) whose [covariances vanish outside the neighbourhoods
`Nᵢ`](hyp:hcov), [`Var(∑ Xᵢ) ≤ b² ∑ᵢ |Nᵢ|`](goal). -/
theorem Var_sum_le_sq_mul_sum_card (X : ι → Ω → ℝ) (N : ι → Finset ι)
    (hcov : ∀ i j, j ∉ N i → D.Cov (X i) (X j) = 0) {b : ℝ} (hb : ∀ i ω, |X i ω| ≤ b) :
    D.Var (fun ω => ∑ i, X i ω) ≤ b ^ 2 * ∑ i, ((N i).card : ℝ) := by
  rw [Var_sum_eq_sum_nbhd D X N hcov, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  calc ∑ j ∈ N i, D.Cov (X i) (X j) ≤ ∑ _j ∈ N i, b ^ 2 :=
        Finset.sum_le_sum fun j _ =>
          (le_abs_self _).trans (abs_Cov_le_sq_of_abs_le D _ _ b (hb i) (hb j))
    _ = b ^ 2 * ((N i).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **The neighbourhood variance bound.** If [`Cov(Xᵢ, Xⱼ) = 0` whenever `j ∉ Nᵢ`](hyp:hcov) for
[a symmetric neighbourhood system](hyp:hsymm), then [`Var(∑ Xᵢ) ≤ ∑ᵢ |Nᵢ| Var Xᵢ`](goal), for
[any design](hyp:D) and [statistics](hyp:X). -/
theorem Var_sum_le_sum_card_mul_Var (X : ι → Ω → ℝ) (N : ι → Finset ι)
    (hsymm : ∀ i j, j ∈ N i → i ∈ N j) (hcov : ∀ i j, j ∉ N i → D.Cov (X i) (X j) = 0) :
    D.Var (fun ω => ∑ i, X i ω) ≤ ∑ i, ((N i).card : ℝ) * D.Var (X i) := by
  rw [Var_sum_eq_sum_nbhd D X N hcov]
  have hswap : ∑ i, ∑ j ∈ N i, D.Var (X j) = ∑ j, ∑ i ∈ N j, D.Var (X j) :=
    Finset.sum_comm' fun i j => by
      simp only [Finset.mem_univ, true_and, and_true]
      exact ⟨hsymm i j, hsymm j i⟩
  calc ∑ i, ∑ j ∈ N i, D.Cov (X i) (X j)
      ≤ ∑ i, ∑ j ∈ N i, (D.Var (X i) + D.Var (X j)) / 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Cov_le_avg D _ _
    _ = (∑ i, ∑ j ∈ N i, D.Var (X i) + ∑ i, ∑ j ∈ N i, D.Var (X j)) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, Finset.sum_div]
    _ = ∑ i, ((N i).card : ℝ) * D.Var (X i) := by
        rw [hswap]
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring

/-- [`Var(∑ᵢ Xᵢ) ≤ ∑ᵢ ∑ⱼ bᵢⱼ`](goal) whenever [`|Cov(Xᵢ, Xⱼ)| ≤ bᵢⱼ`](hyp:hb). -/
theorem Var_sum_le_sum_of_abs_Cov_le (X : ι → Ω → ℝ) (b : ι → ι → ℝ)
    (hb : ∀ i j, |D.Cov (X i) (X j)| ≤ b i j) :
    D.Var (fun ω => ∑ i, X i ω) ≤ ∑ i, ∑ j, b i j := by
  rw [Var_sum_eq_sum_Cov]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (le_abs_self _).trans (hb i j)

omit [Fintype ι] in
/-- A variance bound from a dependency relation: if [terms with nonzero
coefficients](hyp:hcov0) are uncorrelated unless `dep a b` and [every covariance is at most
`B`](hyp:hcov), then [`Var(∑ cₐ Xₐ) ≤ B ∑ₐ |cₐ| ∑_b |c_b| 1{dep a b}`](goal). -/
theorem Var_linear_comb_le_of_dep (S : Finset ι) (c : ι → ℝ) (X : ι → Ω → ℝ)
    (dep : ι → ι → Prop) [∀ a b, Decidable (dep a b)] (B : ℝ)
    (hcov0 : ∀ a b, c a ≠ 0 → c b ≠ 0 → ¬ dep a b → D.Cov (X a) (X b) = 0)
    (hcov : ∀ a b, c a ≠ 0 → c b ≠ 0 → |D.Cov (X a) (X b)| ≤ B) :
    D.Var (fun z => ∑ a ∈ S, c a * X a z)
      ≤ B * ∑ a ∈ S, |c a| * ∑ b ∈ S, (if dep a b then |c b| else 0) := by
  rw [D.Var_linear_comb, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  by_cases ha : c a = 0
  · simp [ha]
  by_cases hb : c b = 0
  · simp [hb]
  by_cases hd : dep a b
  · rw [if_pos hd]
    have := hcov a b ha hb
    calc c a * c b * D.Cov (X a) (X b) ≤ |c a * c b * D.Cov (X a) (X b)| := le_abs_self _
      _ = |c a| * |c b| * |D.Cov (X a) (X b)| := by rw [abs_mul, abs_mul]
      _ ≤ |c a| * |c b| * B := mul_le_mul_of_nonneg_left this (by positivity)
      _ = B * (|c a| * |c b|) := by ring
  · rw [if_neg hd, hcov0 a b ha hb hd]
    simp

end ExperimentLib.Statistics.DesignBased
