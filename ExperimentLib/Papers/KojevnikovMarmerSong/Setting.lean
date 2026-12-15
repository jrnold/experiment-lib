/-
Kojevnikov, Marmer & Song (2021), "Limit theorems for network dependent random variables",
arXiv:1903.01059v6, Section 2: ψ-dependence on a network.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import ExperimentLib.Papers.KojevnikovMarmerSong.Truncation

/-!
# ψ-dependence (Definition 2.2 with Assumption 2.1(a))

A finite family `Y : ι → Ω → ℝ` sits on a network with distance `d : ι → ι → ℕ` (for KMS the
shortest-path distance of the graph `Gₙ`; any `ℕ`-valued function is allowed here). Following
KMS, a function `f : ℝᴬ → ℝ` is measured by its sup-norm and its Lipschitz constant for the
`ℓ¹` distance `∑_{a ∈ A} |x_a − y_a|` (their eq. 2.3). We encode a function of the coordinates
in `A` as a function of the whole vector `x : ι → ℝ` that is `ℓ¹`-Lipschitz in the coordinates of
`A` (`LipOn A L f`); this forces `f` to ignore the other coordinates.

`IsPsiDependent P Y d θ C` says: for all sets `A, B` at distance at least `s > 0`, all `f, g`
with `|f| ≤ M_f`, `LipOn A L_f f`, `|g| ≤ M_g`, `LipOn B L_g g`,
`|Cov(f(Y_A), g(Y_B))| ≤ C |A| |B| (M_f + L_f)(M_g + L_g) θ_s`.
This is KMS Definition 2.2 (ψ-dependence with coefficients `θ`) with the functional `ψ_{a,b}`
bounded as in their Assumption 2.1(a). It is unconditional: KMS condition on a σ-field `𝒞ₙ`
(their "conditional" ψ-dependence); applying the results here to a regular conditional
distribution given `𝒞ₙ` gives the conditional statements, but that step is not formalized.
Only real-valued (`v = 1`) arrays are treated.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace ExperimentLib
namespace KMS

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- The covariance `∫ F G − (∫ F)(∫ G)`. -/
def pcov (P : Measure Ω) (F G : Ω → ℝ) : ℝ :=
  ∫ ω, F ω * G ω ∂P - (∫ ω, F ω ∂P) * ∫ ω, G ω ∂P

/-- `f` is Lipschitz with constant `L` for the `ℓ¹` distance on the coordinates in `A`, and
ignores the other coordinates. -/
def LipOn (A : Finset ι) (L : ℝ) (f : (ι → ℝ) → ℝ) : Prop :=
  ∀ x y : ι → ℝ, |f x - f y| ≤ L * ∑ a ∈ A, |x a - y a|

/-- **ψ-dependence** (KMS Definition 2.2 with Assumption 2.1(a), unconditional, `v = 1`). -/
def IsPsiDependent (P : Measure Ω) (Y : ι → Ω → ℝ) (d : ι → ι → ℕ) (θ : ℕ → ℝ) (C : ℝ) :
    Prop :=
  ∀ (A B : Finset ι) (s : ℕ), 0 < s → (∀ i ∈ A, ∀ j ∈ B, s ≤ d i j) →
    ∀ (f g : (ι → ℝ) → ℝ) (Mf Lf Mg Lg : ℝ), (∀ x, |f x| ≤ Mf) → LipOn A Lf f →
      (∀ x, |g x| ≤ Mg) → LipOn B Lg g →
      |pcov P (fun ω ↦ f (fun i ↦ Y i ω)) (fun ω ↦ g (fun i ↦ Y i ω))| ≤
        C * A.card * B.card * (Mf + Lf) * (Mg + Lg) * θ s

/-- Uniform `p`-th moment bound: `E|Yᵢ|^p ≤ M` for all `i`. -/
structure MomentBound (P : Measure Ω) (Y : ι → Ω → ℝ) (p M : ℝ) : Prop where
  meas : ∀ i, Measurable (Y i)
  int : ∀ i, Integrable (fun ω ↦ |Y i ω| ^ p) P
  bound : ∀ i, ∫ ω, |Y i ω| ^ p ∂P ≤ M

lemma LipOn.continuous [Fintype ι] {A : Finset ι} {L : ℝ} {f : (ι → ℝ) → ℝ}
    (hf : LipOn A L f) : Continuous f := by
  classical
  have hlip : LipschitzWith (Real.toNNReal (max L 0 * A.card)) f := by
    refine LipschitzWith.of_dist_le' fun x y ↦ ?_
    rw [Real.dist_eq]
    refine (hf x y).trans ?_
    have hS : ∑ a ∈ A, |x a - y a| ≤ A.card * dist x y := by
      have : ∀ a ∈ A, |x a - y a| ≤ dist x y := fun a _ ↦ by
        rw [← Real.dist_eq]; exact dist_le_pi_dist x y a
      calc ∑ a ∈ A, |x a - y a| ≤ ∑ _a ∈ A, dist x y := Finset.sum_le_sum this
        _ = A.card * dist x y := by rw [Finset.sum_const, nsmul_eq_mul]
    have hS0 : 0 ≤ ∑ a ∈ A, |x a - y a| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    calc L * ∑ a ∈ A, |x a - y a| ≤ max L 0 * ∑ a ∈ A, |x a - y a| :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hS0
      _ ≤ max L 0 * (A.card * dist x y) :=
          mul_le_mul_of_nonneg_left hS (le_max_right _ _)
      _ = max L 0 * A.card * dist x y := by ring
  exact hlip.continuous

end KMS
end ExperimentLib
