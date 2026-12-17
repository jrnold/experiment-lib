/-
Ogburn et al., assumptions (A2b) and (A3b): latent dependence up to two ties.

The paper writes (A2b) as "`ε_{X_i} ⊥ ε_{X_j}` and `ε_{Y_i} ⊥ ε_{Y_j}` for `i, j` such that
`A_ij = 0` and `∃! k` with `A_ik = A_kj = 1`", and (A3b) the same way for `ε_C`. Two things are
wrong with it.

* **`∃!` for `∄`.** Read literally, independence is required only for pairs at distance two with
  exactly one mutual contact, and nothing is required of pairs three or more ties apart.
  `UniqueContactIndep` is that reading; on a graph with no ties it holds for every law
  (`uniqueContactIndep_emptyGraph`), including a law in which every unit's error is the same coin,
  whose sample mean has variance `1/4` for every `n` (`uniqueContactIndep_allows_dependence`). The
  intended condition (§3.5 and the appendix use it) is "no tie and no mutual contact", that is
  `j ∉ B₂(i)` (`mem_ball_two_iff`).
* **Pairwise is not enough.** Even with `∄`, the assumption is pairwise. The proof of Theorem 1
  needs dependency neighbourhoods: the summands of units at distance more than two from `i`
  must be jointly independent of `i`'s, and §3.5 asserts `{C_I} ⊥ {C_J}` for whole sets.
  `farPairIndep_counterexample`: on `n = 2ᵏ − 1` units with no ties, the errors
  `ε_S = ∏_{i ∈ S} ξᵢ` (`S` a nonempty subset of `k` fair signs) are pairwise independent,
  identically distributed, mean zero and bounded, so (A2a) and the corrected pairwise (A2b)
  hold on a graph with no ties (`K = 0`). Their sum is `∏(1 + ξᵢ) − 1`, which is `−1` except with
  probability `2⁻ᵏ`, so the standardized sum does not converge to `N(0, 1)` (`pairwise_not_clt`).
  With `Yᵢ = ε_{Y_i}` (no treatment effect) the first-order term of the TMLE is this sum.

The repair is to state (A2b) and (A3b) as joint independence of sets of errors more than two
ties apart. The latent law of `latent_indep_of_far` satisfies that form, and `ballDepGraph` turns it
into the dependency graph Lemma 1 needs.
-/
module

public import ExperimentLib.Papers.Ogburn.Lemma1

@[expose] public section

open scoped BigOperators
open Finset Filter Topology MeasureTheory ProbabilityTheory
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace Ogburn

/-! ### The empty graph -/

/-- The [graph with no ties](goal) on [units `ι`](hyp:ι): `A_ij = 1` only for `i = j`. -/
def emptyGraph (ι : Type*) [DecidableEq ι] : Graph ι where
  N _ := ∅
  symm _ _ := by simp
  irrefl _ := by simp

/-- [Every ball of the empty graph is the unit itself](goal). -/
lemma emptyGraph_ball (ι : Type*) [DecidableEq ι] (r : ℕ) (i : ι) :
    (emptyGraph ι).ball r i = {i} := by
  induction r with
  | zero => rfl
  | succ r ih =>
    ext j
    rw [Graph.mem_ball_succ, ih]
    simp [Graph.cnbhd, emptyGraph]

/-- [`j ∈ B₂(i)` iff `i` and `j` share a tie or a mutual contact](goal), with the paper's
convention `A_ii = 1` (`A_ij = 1` iff `j ∈ N[i]`). -/
lemma mem_ball_two_iff {ι : Type*} [DecidableEq ι] (G : Graph ι) (i j : ι) :
    j ∈ G.ball 2 i ↔ ∃ k, k ∈ G.cnbhd i ∧ j ∈ G.cnbhd k := by
  rw [Graph.mem_ball_succ, Graph.ball_one]

/-! ### The printed and the corrected (A2b) -/

section Defs

variable {ι Ω β γ : Type*} [Fintype Ω]

/-- [Two statistics are independent under a finite law](goal):
`E[g(X) h(Y)] = E[g(X)] E[h(Y)]` for all real functions `g` and `h`. -/
def PairIndep (P : FiniteDesign Ω) (X : Ω → β) (Y : Ω → γ) : Prop :=
  ∀ (g : β → ℝ) (h : γ → ℝ), P.E (fun ω => g (X ω) * h (Y ω))
    = P.E (fun ω => g (X ω)) * P.E (fun ω => h (Y ω))

variable [DecidableEq ι]

/-- **(A2b) as printed.** For [a network](hyp:G), [a law](hyp:P) and [unit errors](hyp:e):
[`eᵢ ⊥ eⱼ` whenever `A_ij = 0` and there is exactly one `k` with `A_ik = A_kj = 1`](goal). -/
def UniqueContactIndep (G : Graph ι) (P : FiniteDesign Ω) (e : ι → Ω → β) : Prop :=
  ∀ i j, j ∉ G.cnbhd i → (∃! k, k ∈ G.cnbhd i ∧ j ∈ G.cnbhd k) → PairIndep P (e i) (e j)

/-- **(A2b) as intended, pairwise.** [`eᵢ ⊥ eⱼ` whenever `i` and `j` share no tie and no mutual
contact, that is `j ∉ B₂(i)`](goal). -/
def FarPairIndep (G : Graph ι) (P : FiniteDesign Ω) (e : ι → Ω → β) : Prop :=
  ∀ i j, j ∉ G.ball 2 i → PairIndep P (e i) (e j)

/-- [The printed (A2b) holds for every law on a graph with no ties](goal): no pair has a unique
mutual contact. -/
theorem uniqueContactIndep_emptyGraph (P : FiniteDesign Ω) (e : ι → Ω → β) :
    UniqueContactIndep (emptyGraph ι) P e := by
  intro i j hj ⟨k, ⟨hk, hjk⟩, _⟩
  simp only [Graph.cnbhd, emptyGraph, insert_empty_eq, mem_singleton] at hk hjk hj
  exact absurd (hjk.trans hk) hj

end Defs

/-- **The printed (A2b) allows complete dependence.** On [the graph with no ties on `n + 2`
units](hyp:n), let every unit's error be [the same fair coin](hyp:coin). Then [the printed
(A2b) holds, the intended (A2b) fails, and the sample mean of the errors has variance `1/4` for
every `n`](goal). With `Yᵢ` equal to the error (no treatment effect), `√n(Ȳ − EȲ)` diverges
although the graph has no ties (`K = 0`). -/
theorem uniqueContactIndep_allows_dependence (n : ℕ) :
    UniqueContactIndep (emptyGraph (Fin (n + 2))) coin (fun _ b => b) ∧
      ¬ FarPairIndep (emptyGraph (Fin (n + 2))) coin (fun _ b => b) ∧
      coin.Var (fun b => (1 / ((n : ℝ) + 2)) * ∑ _i : Fin (n + 2), bit b) = 1 / 4 := by
  refine ⟨uniqueContactIndep_emptyGraph _ _, fun h => ?_, ?_⟩
  · have h01 := h 0 1 (by rw [emptyGraph_ball]; simp) bit bit
    simp [FiniteDesign.E, coin, bit] at h01
  · have e : (fun b => (1 / ((n : ℝ) + 2)) * ∑ _i : Fin (n + 2), bit b) = bit := by
      funext b
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp
    rw [e]
    simp [FiniteDesign.Var, FiniteDesign.E, coin, bit]
    norm_num

/-! ### Pairwise independence does not give a dependency graph -/

section Pairwise

/-- [`k` independent fair signs](goal). -/
noncomputable def signs (k : ℕ) : FiniteDesign (Fin k → Bool) := prodDesign fun _ => coin

/-- The [units of the example](goal): the nonempty subsets `S` of the `k` signs, so
`n = 2ᵏ − 1`. -/
abbrev SubUnit (k : ℕ) := {S : Finset (Fin k) // S.Nonempty}

/-- The [error of unit `S`](goal): `ε_S = ∏_{i ∈ S} ξᵢ`. -/
noncomputable def subErr (k : ℕ) (S : SubUnit k) (w : Fin k → Bool) : ℝ := ∏ i ∈ S.1, sgn (w i)

/-- The [sum of all the errors](goal). -/
noncomputable def subSum (k : ℕ) (w : Fin k → Bool) : ℝ := ∑ S : SubUnit k, subErr k S w

lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> norm_num [sgn]

lemma prod_eq_prod_univ_ite {k : ℕ} (S : Finset (Fin k)) (f : Fin k → ℝ) :
    ∏ i ∈ S, f i = ∏ i, if i ∈ S then f i else 1 := by
  rw [Finset.prod_ite_mem, Finset.univ_inter]

/-- [A product of signs over a nonempty set has mean zero](goal). -/
lemma E_prod_sgn (k : ℕ) (S : Finset (Fin k)) (hS : S.Nonempty) :
    (signs k).E (fun w => ∏ i ∈ S, sgn (w i)) = 0 := by
  have h := FiniteDesign.E_prod_prod (fun _ : Fin k => coin)
    (fun i b => if i ∈ S then sgn b else 1)
  have e : (fun w : Fin k → Bool => ∏ i, (fun i b => if i ∈ S then sgn b else (1 : ℝ)) i (w i))
      = fun w => ∏ i ∈ S, sgn (w i) := by
    funext w; exact (prod_eq_prod_univ_ite S _).symm
  rw [e] at h
  rw [show signs k = prodDesign fun _ => coin from rfl, h]
  obtain ⟨j, hj⟩ := hS
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  simp [hj, FiniteDesign.E, coin, sgn, Fintype.sum_bool]

/-- [Products of signs multiply by symmetric difference](goal), since `ξᵢ² = 1`. -/
lemma prod_sgn_mul {k : ℕ} (S T : Finset (Fin k)) (w : Fin k → Bool) :
    (∏ i ∈ S, sgn (w i)) * (∏ i ∈ T, sgn (w i)) = ∏ i ∈ symmDiff S T, sgn (w i) := by
  rw [prod_eq_prod_univ_ite S, prod_eq_prod_univ_ite T, prod_eq_prod_univ_ite (symmDiff S T),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
    simp [Finset.mem_symmDiff, hS, hT, sgn_mul_self]

/-- [A product of signs is `±1`](goal). -/
lemma prod_sgn_pm {k : ℕ} (S : Finset (Fin k)) (w : Fin k → Bool) :
    (∏ i ∈ S, sgn (w i)) = 1 ∨ (∏ i ∈ S, sgn (w i)) = -1 := by
  refine Finset.induction_on S (by simp) ?_
  intro a S ha ih
  rw [Finset.prod_insert ha]
  rcases ih with h | h <;> rw [h] <;> cases w a <;> norm_num [sgn]

/-- On `±1`, [every function is affine](goal). -/
lemma affine_of_pm (g : ℝ → ℝ) {x : ℝ} (hx : x = 1 ∨ x = -1) :
    g x = (g 1 + g (-1)) / 2 + (g 1 - g (-1)) / 2 * x := by
  rcases hx with rfl | rfl <;> ring

/-- **Each error is a fair sign (A2a).** [For every unit `S` and every `g`,
`E[g(ε_S)] = (g(1) + g(−1))/2`](goal): the errors are identically distributed with mean zero. -/
theorem subErr_law (k : ℕ) (S : SubUnit k) (g : ℝ → ℝ) :
    (signs k).E (fun w => g (subErr k S w)) = (g 1 + g (-1)) / 2 := by
  rw [(signs k).E_congr (X := fun w => g (subErr k S w))
      (Y := fun w => (g 1 + g (-1)) / 2 + (g 1 - g (-1)) / 2 * subErr k S w)
      fun w => affine_of_pm g (prod_sgn_pm S.1 w), FiniteDesign.E_add,
    FiniteDesign.E_const, FiniteDesign.E_const_mul]
  rw [show (signs k).E (subErr k S) = 0 from E_prod_sgn k S.1 S.2, mul_zero, add_zero]

/-- **The errors are pairwise independent.** For [distinct units](hyp:hST), [`ε_S ⊥ ε_T`](goal):
`ε_S ε_T = ε_{S Δ T}` has mean zero, and two `±1` variables with mean zero and zero product mean
are independent. -/
theorem subErr_pairIndep (k : ℕ) {S T : SubUnit k} (hST : S ≠ T) :
    PairIndep (signs k) (subErr k S) (subErr k T) := by
  intro g h
  have hne : (symmDiff S.1 T.1).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    exact hST (Subtype.ext (symmDiff_eq_bot.mp (by rw [Finset.bot_eq_empty]; exact he)))
  have hX : (signs k).E (subErr k S) = 0 := E_prod_sgn k S.1 S.2
  have hY : (signs k).E (subErr k T) = 0 := E_prod_sgn k T.1 T.2
  have hXY : (signs k).E (fun w => subErr k S w * subErr k T w) = 0 := by
    simp only [subErr, prod_sgn_mul]
    exact E_prod_sgn k _ hne
  set a := (g 1 + g (-1)) / 2
  set b := (g 1 - g (-1)) / 2
  set a' := (h 1 + h (-1)) / 2
  set b' := (h 1 - h (-1)) / 2
  have hg : ∀ w, g (subErr k S w) = a + b * subErr k S w :=
    fun w => affine_of_pm g (prod_sgn_pm S.1 w)
  have hh : ∀ w, h (subErr k T w) = a' + b' * subErr k T w :=
    fun w => affine_of_pm h (prod_sgn_pm T.1 w)
  have lhs : (signs k).E (fun w => g (subErr k S w) * h (subErr k T w)) = a * a' := by
    rw [(signs k).E_congr (Y := fun w => (a * a' + (a * b') * subErr k T w)
        + ((b * a') * subErr k S w + (b * b') * (subErr k S w * subErr k T w))) fun w => by
      rw [hg, hh]; ring]
    rw [FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_const,
      FiniteDesign.E_const_mul, FiniteDesign.E_const_mul, FiniteDesign.E_const_mul, hX, hY, hXY]
    ring
  rw [lhs, subErr_law, subErr_law]

/-- [The sum of the errors is `∏(1 + ξᵢ) − 1`](goal), which is `2ᵏ − 1` if every sign is `+1`
and `−1` otherwise. -/
lemma subSum_eq (k : ℕ) (w : Fin k → Bool) :
    subSum k w = if (∀ i, w i = true) then (2 : ℝ) ^ k - 1 else -1 := by
  have h1 : subSum k w = ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter Finset.Nonempty,
      ∏ i ∈ S, sgn (w i) := by
    unfold subSum subErr
    exact (Finset.sum_subtype _ (fun S => by simp) (fun S => ∏ i ∈ S, sgn (w i))).symm
  have h2 : ∏ i : Fin k, (1 + sgn (w i))
      = ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter Finset.Nonempty,
        ∏ i ∈ S, sgn (w i) + 1 := by
    rw [Finset.prod_one_add, Finset.powerset_univ,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ Finset.Nonempty]
    congr 1
    have : (Finset.univ : Finset (Finset (Fin k))).filter (fun S => ¬ S.Nonempty) = {∅} := by
      ext S; simp [Finset.not_nonempty_iff_eq_empty]
    rw [this, Finset.sum_singleton, Finset.prod_empty]
  rw [h1, eq_sub_of_add_eq h2.symm]
  split_ifs with hw
  · rw [Finset.prod_congr rfl (g := fun _ => (2 : ℝ)) fun i _ => by rw [hw i]; norm_num [sgn],
      Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  · push Not at hw
    obtain ⟨i, hi⟩ := hw
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp at hi; simp [hi, sgn])]
    ring

/-- [Every sign is `+1` with probability `2⁻ᵏ`](goal). -/
lemma Pr_allTrue (k : ℕ) : (signs k).Pr (fun w => ∀ i, w i = true) = (1 / 2) ^ k := by
  unfold FiniteDesign.Pr
  have h := FiniteDesign.E_prod_prod (fun _ : Fin k => coin) (fun _ b => if b then (1 : ℝ) else 0)
  have e : FiniteDesign.ind (fun w : Fin k → Bool => ∀ i, w i = true)
      = fun w => ∏ i, (fun _ b => if b then (1 : ℝ) else 0) i (w i) := by
    funext w
    by_cases hw : ∀ i, w i = true
    · simp [FiniteDesign.ind, hw]
    · have hw' := hw
      push Not at hw'
      obtain ⟨i, hi⟩ := hw'
      simp only [Bool.not_eq_true] at hi
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]
      simp [FiniteDesign.ind, hw]
  rw [e, show signs k = prodDesign fun _ => coin from rfl, h]
  simp [FiniteDesign.E, coin]

/-- [The sum of the errors has second moment `2ᵏ − 1`](goal), the number of units. -/
lemma E_subSum_sq (k : ℕ) : (signs k).E (fun w => subSum k w ^ 2) = (2 : ℝ) ^ k - 1 := by
  have hp := Pr_allTrue k
  unfold FiniteDesign.Pr at hp
  rw [(signs k).E_congr (Y := fun w => 1 + (((2 : ℝ) ^ k - 1) ^ 2 - 1)
      * FiniteDesign.ind (fun w : Fin k → Bool => ∀ i, w i = true) w) fun w => by
    rw [subSum_eq]; split_ifs with hw <;> simp [FiniteDesign.ind, hw]]
  rw [FiniteDesign.E_add, FiniteDesign.E_const, FiniteDesign.E_const_mul, hp]
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  rw [div_pow, one_pow]
  field_simp
  ring

/-- **The standardized sum puts no mass below `−1/2`** for [`k ≥ 3`](hyp:hk): it is
`−1/√(2ᵏ − 1) > −1/2` or `√(2ᵏ − 1) > 0`. -/
lemma Pr_subSum_le (k : ℕ) (hk : 3 ≤ k) :
    (signs k).Pr (fun w => subSum k w / Real.sqrt ((signs k).E (fun w => subSum k w ^ 2))
      ≤ -1 / 2) = 0 := by
  rw [E_subSum_sq]
  have h8 : (8 : ℝ) ≤ 2 ^ k := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hs : 2 < Real.sqrt ((2 : ℝ) ^ k - 1) :=
    (Real.lt_sqrt (by norm_num)).mpr (by nlinarith)
  have hspos : 0 < Real.sqrt ((2 : ℝ) ^ k - 1) := by linarith
  rw [(signs k).Pr_congr _ (fun _ => False) fun w => by
    rw [subSum_eq]
    constructor
    · intro hle
      split_ifs at hle with hw
      · have : 0 < ((2 : ℝ) ^ k - 1) / Real.sqrt ((2 : ℝ) ^ k - 1) :=
          div_pos (by linarith) hspos
        linarith
      · rw [div_le_iff₀ hspos] at hle
        nlinarith
    · exact False.elim]
  unfold FiniteDesign.Pr
  rw [(signs k).E_congr (Y := fun _ => (0 : ℝ)) fun w => by simp [FiniteDesign.ind]]
  exact FiniteDesign.E_const _ _

/-- **Pairwise (A2b) on a graph with no ties (`K = 0`), and every other hypothesis of Lemma 1.** On
[the graph with no ties on the `2ᵏ − 1` units `S`](hyp:k), [the intended pairwise (A2b) holds, each
error is a fair sign (A2a, mean zero, bounded by `1`), and the sum has mean `0` and variance
`2ᵏ − 1`, one per unit](goal). -/
theorem farPairIndep_counterexample (k : ℕ) :
    FarPairIndep (emptyGraph (SubUnit k)) (signs k) (subErr k) ∧
      (∀ S (g : ℝ → ℝ), (signs k).E (fun w => g (subErr k S w)) = (g 1 + g (-1)) / 2) ∧
      (∀ S w, |subErr k S w| ≤ 1) ∧
      (signs k).E (subSum k) = 0 ∧
      (signs k).E (fun w => subSum k w ^ 2) = (2 : ℝ) ^ k - 1 := by
  refine ⟨fun S T hT => subErr_pairIndep k ?_, subErr_law k, fun S w => ?_, ?_, E_subSum_sq k⟩
  · intro h
    apply hT
    rw [h, emptyGraph_ball]
    exact Finset.mem_singleton_self _
  · rcases prod_sgn_pm S.1 w with h | h <;> simp [subErr, h]
  · unfold subSum
    rw [FiniteDesign.E_sum]
    exact Finset.sum_eq_zero fun S _ => E_prod_sgn k S.1 S.2

/-- **Pairwise independence does not give a CLT.** For [the subset-product errors](hyp:k), [the
CDFs of the standardized sums `∑ ε_S/√Var(∑ ε_S)` do not converge to `Φ`](goal): at `−1/2` they
are `0` for every `k ≥ 3`, while `Φ(−1/2) > 0`. So the pairwise (A2b) and (A3b) do not deliver
the dependency neighbourhoods that the proof of Theorem 1 uses. -/
theorem pairwise_not_clt :
    ¬ ∀ s : ℝ, Tendsto (fun k => (signs k).Pr (fun w => subSum k w
        / Real.sqrt ((signs k).E (fun w => subSum k w ^ 2)) ≤ s)) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Iic s))) := by
  intro h
  have e := h (-1 / 2)
  have h0 : (fun k => (signs k).Pr (fun w => subSum k w
      / Real.sqrt ((signs k).E (fun w => subSum k w ^ 2)) ≤ -1 / 2)) =ᶠ[atTop] fun _ => 0 :=
    Filter.eventually_atTop.mpr ⟨3, fun k hk => Pr_subSum_le k hk⟩
  have := tendsto_nhds_unique (e.congr' h0) tendsto_const_nhds
  linarith [stdNormal_neg_half_pos]

end Pairwise

end Ogburn
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.Ogburn

@[deprecated (since := "2026-12-13")] alias A2bPrinted := UniqueContactIndep
@[deprecated (since := "2026-12-13")] alias A2bPairwise := FarPairIndep
@[deprecated (since := "2026-12-13")] alias a2bPrinted_emptyGraph := uniqueContactIndep_emptyGraph
@[deprecated (since := "2026-12-13")] alias a2b_printed_counterexample
:= uniqueContactIndep_allows_dependence
@[deprecated (since := "2026-12-13")] alias a2b_pairwise_counterexample
:= farPairIndep_counterexample

end ExperimentLib.Ogburn
