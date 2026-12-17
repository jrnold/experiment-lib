/-
M21d: Basse & Airoldi (2018, arXiv:1705.05752), §3 (`k`-local interference) and §§4.2–4.3
(effective treatments and informative sets). See `docs/notes/basse-airoldi-proof-check.md`.

Reference groups `S i ∋ i` (B&A's `𝒩ᵢ⁽ᵏ⁾`, e.g. the hop ball `G.ball k i` of `GraphBall.lean`)
and the HT estimator `htGrp` for the two group exposures come from `ReferenceGroups.lean`, where
`exists_unbiased_gate_iff` shows it is unbiased under `k`-local interference whenever the
exposures have positive probability (B&A §3, "can be shown to be unbiased", citing Aronow &
Samii). The design here is the Bernoulli design `design (C := U) p`, B&A's BD at `p = 1/2`.

* Exposure probabilities `p^|Sᵢ|`, `p^|Sᵢ ∪ Sⱼ|`, and `p^|Sᵢ|(1 − p)^|Sⱼ|·1(Sᵢ ∩ Sⱼ = ∅)`
  (`expProb_grp_*`, `jointProb_grp_*`); exact variance for any `p` (`var_htGrp_bernoulli`).
* **Proposition 2** (`var_htExp_grpExp_eq`): the three displays of §3 at `p = 1/2`, exactly as
  printed (the proof in the appendix is right).
* **Example 3** (Erdős–Rényi `G(N, p)`, `k = 1`): for constant outcomes the expected variance is
  the appendix's `h_N` (`E_er_var_const`, exact, confirming the appendix computation); for
  outcomes in `[K, M]` it lies between `h_N(K)` and `h_N(M)` (`E_er_var_bounds`). **The dense-case
  bound is misstated**: the paper claims `E_G Var ≥ 4e^{(N−1)/√N}K²/N` for `p ≥ 1/√N`, using
  `(1 + 1/√N)^{N−1} ≈ e^{(N−1)/√N}`, an overestimate by a factor `≈ e^{1/2}`. Counterexample:
  `N = 36`, `p = 1/6`, `K = 20`, outcomes `≡ 21` (`E_var_htExp_printed_dense_fails`). Corrected:
  `E_G Var ≥ 4K²(1 + p)^{N−1}/N ≥ 4K² e^{√N − 1}/N` (`E_var_htExp_ge_dense`), which still
  diverges, so the paper's conclusion stands. The sparse case `p ≤ 1/N` is right:
  `E_G Var ≤ 41 M²/N` (`E_var_htExp_le_sparse`).
* **§4.3, eq. (5)**: under the Bernoulli design the informative set of `Yᵢ(Z)` has `2^{N − |Gᵢ|}`
  elements and there are `Eᵢ = 2^{|Gᵢ|}` effective treatments, so `Fᵢ = 1/Eᵢ`
  (`card_informative`, `card_effective`, `fraction_informative`); Table 1 is `Gᵢ = {i}`,
  `Gᵢ = N̄(i)`, `Gᵢ = univ`. Table 2's expectations: `E_G Eᵢ = 2(1 + p)^{N−1}` and
  `E_G Fᵢ = (1 − p/2)^{N−1}/2` (`E_er_effective`, `E_er_fraction`).
-/
module

public import ExperimentLib.Papers.BasseAiroldi.BasseAiroldi
public import ExperimentLib.Core.Design.ErdosRenyi
public import ExperimentLib.Core.Exposure.ExposureCluster
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

/-! ### Group-exposure probabilities under the Bernoulli design -/

section Probabilities

variable {U : Type*} [Fintype U] [DecidableEq U] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

/-- `Pr(Sᵢ all treated) = p^|Sᵢ|`, for [reference groups](hyp:S) and [a unit](hyp:i). -/
theorem expProb_grp_true (S : U → Finset U) (i : U) :
    expProb (design (C := U) p hp0 hp1) (fun z => z) (grpExp S true) i = p ^ (S i).card := by
  unfold expProb
  rw [← Pr_all_true p hp0 hp1 (S i)]
  exact FiniteDesign.Pr_congr _ _ _ fun _ => Iff.rfl

/-- `Pr(Sᵢ all in control) = (1 − p)^|Sᵢ|`, for [reference groups](hyp:S) and [a unit](hyp:i). -/
theorem expProb_grp_false (S : U → Finset U) (i : U) :
    expProb (design (C := U) p hp0 hp1) (fun z => z) (grpExp S false) i
      = (1 - p) ^ (S i).card := by
  unfold expProb
  rw [← Pr_all_false p hp0 hp1 (S i)]
  exact FiniteDesign.Pr_congr _ _ _ fun _ => Iff.rfl

/-- `Pr(Sᵢ ∪ Sⱼ all treated) = p^|Sᵢ ∪ Sⱼ|`. -/
theorem jointProb_grp_true_true (S : U → Finset U) (i j : U) :
    jointProb (design (C := U) p hp0 hp1) (fun z => z) (grpExp S true) (grpExp S true) i j
      = p ^ (S i ∪ S j).card := by
  unfold jointProb
  rw [← Pr_all_true p hp0 hp1]
  refine FiniteDesign.Pr_congr _ _ _ fun z => ?_
  simp only [grpExp, Finset.mem_union]
  exact ⟨fun h c hc => hc.elim (h.1 c) (h.2 c), fun h => ⟨fun c hc => h c (Or.inl hc),
    fun c hc => h c (Or.inr hc)⟩⟩

/-- `Pr(Sᵢ ∪ Sⱼ all in control) = (1 − p)^|Sᵢ ∪ Sⱼ|`. -/
theorem jointProb_grp_false_false (S : U → Finset U) (i j : U) :
    jointProb (design (C := U) p hp0 hp1) (fun z => z) (grpExp S false) (grpExp S false) i j
      = (1 - p) ^ (S i ∪ S j).card := by
  unfold jointProb
  rw [← Pr_all_false p hp0 hp1]
  refine FiniteDesign.Pr_congr _ _ _ fun z => ?_
  simp only [grpExp, Finset.mem_union]
  exact ⟨fun h c hc => hc.elim (h.1 c) (h.2 c), fun h => ⟨fun c hc => h c (Or.inl hc),
    fun c hc => h c (Or.inr hc)⟩⟩

/-- `Pr(Sᵢ all treated, Sⱼ all in control)` is `p^|Sᵢ|(1 − p)^|Sⱼ|` if the groups are disjoint
and `0` otherwise. -/
theorem jointProb_grp_true_false (S : U → Finset U) (i j : U) :
    jointProb (design (C := U) p hp0 hp1) (fun z => z) (grpExp S true) (grpExp S false) i j
      = if Disjoint (S i) (S j) then p ^ (S i).card * (1 - p) ^ (S j).card else 0 := by
  set D := design (C := U) p hp0 hp1
  unfold jointProb
  split_ifs with hd
  · rw [← E_T1 p hp0 hp1, ← E_T0 p hp0 hp1, ← E_mul_block p hp0 hp1 (S i)
      (T1 (S i)) (T0 (S j))
      (fun z z' h => Finset.prod_congr rfl fun c hc => by rw [h c hc])
      (fun z z' h => Finset.prod_congr rfl fun c hc => by
        rw [h c fun hci => Finset.disjoint_left.mp hd hci hc])]
    refine FiniteDesign.E_congr _ fun z => ?_
    unfold FiniteDesign.ind
    rcases T1_eq_one_or_zero (S i) z with ⟨h1, hall1⟩ | h1 <;>
      rcases T0_eq_one_or_zero (S j) z with ⟨h0, hall0⟩ | h0
    · rw [if_pos ⟨hall1, hall0⟩, h1, h0, one_mul]
    · rw [h0, mul_zero, if_neg]
      rintro ⟨-, h⟩
      rw [T0, Finset.prod_eq_one fun c hc => by simp [h c hc]] at h0
      exact one_ne_zero h0
    · rw [h1, zero_mul, if_neg]
      rintro ⟨h, -⟩
      rw [T1, Finset.prod_eq_one fun c hc => by simp [h c hc]] at h1
      exact one_ne_zero h1
    · rw [h1, zero_mul, if_neg]
      rintro ⟨h, -⟩
      rw [T1, Finset.prod_eq_one fun c hc => by simp [h c hc]] at h1
      exact one_ne_zero h1
  · rw [Finset.not_disjoint_iff] at hd
    obtain ⟨c, hci, hcj⟩ := hd
    unfold FiniteDesign.Pr
    rw [D.E_congr (Y := fun _ => 0) fun z => by
      unfold FiniteDesign.ind
      rw [if_neg]
      rintro ⟨h1, h0⟩
      have := (h1 c hci).symm.trans (h0 c hcj)
      exact Bool.noConfusion this]
    exact D.E_const 0

/-- `Pr(Sᵢ all in control, Sⱼ all treated)` is `(1 − p)^|Sᵢ| p^|Sⱼ|` if the groups are disjoint
and `0` otherwise. -/
theorem jointProb_grp_false_true (S : U → Finset U) (i j : U) :
    jointProb (design (C := U) p hp0 hp1) (fun z => z) (grpExp S false) (grpExp S true) i j
      = if Disjoint (S i) (S j) then (1 - p) ^ (S i).card * p ^ (S j).card else 0 := by
  have : jointProb (design (C := U) p hp0 hp1) (fun z => z) (grpExp S false) (grpExp S true) i j
      = jointProb (design (C := U) p hp0 hp1) (fun z => z) (grpExp S true) (grpExp S false) j
      i := by
    unfold jointProb; exact FiniteDesign.Pr_congr _ _ _ fun _ => and_comm
  rw [this, jointProb_grp_true_false]
  by_cases hd : Disjoint (S i) (S j)
  · rw [if_pos hd.symm, if_pos hd]; ring
  · rw [if_neg (fun h => hd h.symm), if_neg hd]

end Probabilities

/-! ### The exact variance and Proposition 2 -/

section Variance

variable {U : Type*} [Fintype U] [DecidableEq U]

omit [Fintype U] in
lemma pow_div_pow_union (q : ℝ) (hq : q ≠ 0) (s t : Finset U) :
    q ^ (s ∪ t).card / (q ^ s.card * q ^ t.card) = (1 / q) ^ (s ∩ t).card := by
  have h := Finset.card_union_add_card_inter s t
  rw [div_eq_iff (by positivity), one_div_pow, ← pow_add, ← h, pow_add]
  field_simp

/-- **Exact variance under the Bernoulli design, any `p`.** For [reference groups](hyp:S), [a
schedule that respects them](hyp:hμ) and [`0 < p < 1`](hyp:hp0,hp1), [the variance of the HT
estimator](goal) is `(1/N²) ∑ᵢ ∑ⱼ [aᵢaⱼ(p^{−|Sᵢ∩Sⱼ|} − 1) + bᵢbⱼ((1−p)^{−|Sᵢ∩Sⱼ|} − 1) +
(aᵢbⱼ + bᵢaⱼ)·1(Sᵢ ∩ Sⱼ ≠ ∅)]` with `aᵢ = Yᵢ(A)`, `bᵢ = Yᵢ(B)`, over all ordered pairs. -/
theorem var_htGrp_bernoulli {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (S : U → Finset U)
    (μ : U → (U → Bool) → ℝ) (hμ : RespectsGroups S μ) :
    (design (C := U) p hp0.le hp1.le).Var
        (htExp (design (C := U) p hp0.le hp1.le) (fun z => z) (grpExp S true) (grpExp S false) μ)
      = (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ i, ∑ j,
        (μ i (fun _ => true) * μ j (fun _ => true) * ((1 / p) ^ (S i ∩ S j).card - 1)
          + μ i (fun _ => false) * μ j (fun _ => false)
            * ((1 / (1 - p)) ^ (S i ∩ S j).card - 1)
          + (μ i (fun _ => true) * μ j (fun _ => false)
              + μ i (fun _ => false) * μ j (fun _ => true))
            * (if Disjoint (S i) (S j) then 0 else 1)) := by
  have hq : (1 - p) ≠ 0 := by linarith
  rw [var_htExp _ _ _ _ μ (exposureSpec_of_respects hμ)
    (fun i => by rw [expProb_grp_true]; positivity)
    (fun i => by rw [expProb_grp_false]; exact pow_ne_zero _ hq)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [infl, expProb_grp_true, expProb_grp_false, jointProb_grp_true_true,
    jointProb_grp_false_false, jointProb_grp_true_false, jointProb_grp_false_true,
    pow_div_pow_union p hp0.ne' (S i) (S j), pow_div_pow_union (1 - p) hq (S i) (S j)]
  have hpi : p ^ (S i).card ≠ 0 := by positivity
  have hpj : p ^ (S j).card ≠ 0 := by positivity
  have hqi : (1 - p) ^ (S i).card ≠ 0 := pow_ne_zero _ hq
  have hqj : (1 - p) ^ (S j).card ≠ 0 := pow_ne_zero _ hq
  split_ifs
  · rw [div_self (mul_ne_zero hpi hqj), div_self (mul_ne_zero hqi hpj)]; ring
  · simp only [zero_div]; ring

/-- **Basse & Airoldi, Proposition 2.** Under the Bernoulli design (`p = 1/2`), for [reference
groups that contain their unit](hyp:hS) (e.g. `k`-hop balls) and [a schedule that respects
them](hyp:hμ), [`Var θ̂ = Var θ̂_A + Var θ̂_B − 2 Cov(θ̂_A, θ̂_B)` with
`Var θ̂_A = (1/N²)[∑ᵢ (2^{|Sᵢ|} − 1)Yᵢ(A)² + ∑ᵢ ∑_{j≠i} (2^{|Sᵢ∩Sⱼ|} − 1)Yᵢ(A)Yⱼ(A)]`, the same
for `B`, and `Cov = −(1/N²)[∑ᵢ Yᵢ(A)Yᵢ(B) + ∑ᵢ ∑_{j≠i} Yᵢ(A)Yⱼ(B)·1(|Sᵢ ∩ Sⱼ| > 0)]`](goal). -/
theorem var_htExp_grpExp_eq (S : U → Finset U) (hS : ∀ i, i ∈ S i)
    (μ : U → (U → Bool) → ℝ) (hμ : RespectsGroups S μ) :
    let D := bd U
    let a : U → ℝ := fun i => μ i fun _ => true
    let b : U → ℝ := fun i => μ i fun _ => false
    D.Var (htExp D (fun z => z) (grpExp S true) (grpExp S false) μ)
        = D.Var (hatY D (fun z => z) (grpExp S true) a)
        + D.Var (hatY D (fun z => z) (grpExp S false) b)
          - 2 * D.Cov (hatY D (fun z => z) (grpExp S true) a)
          (hatY D (fun z => z) (grpExp S false) b)
      ∧ D.Var (hatY D (fun z => z) (grpExp S true) a) = (1 / (Fintype.card U : ℝ)) ^ 2 *
          (∑ i, (2 ^ (S i).card - 1) * a i ^ 2
            + ∑ i, ∑ j ∈ univ.erase i, (2 ^ (S i ∩ S j).card - 1) * a i * a j)
      ∧ D.Var (hatY D (fun z => z) (grpExp S false) b) = (1 / (Fintype.card U : ℝ)) ^ 2 *
          (∑ i, (2 ^ (S i).card - 1) * b i ^ 2
            + ∑ i, ∑ j ∈ univ.erase i, (2 ^ (S i ∩ S j).card - 1) * b i * b j)
      ∧ D.Cov (hatY D (fun z => z) (grpExp S true) a) (hatY D (fun z => z) (grpExp S false) b)
          = -(1 / (Fintype.card U : ℝ)) ^ 2 * (∑ i, a i * b i
            + ∑ i, ∑ j ∈ univ.erase i, (if Disjoint (S i) (S j) then 0 else 1) * a i * b j) := by
  intro D a b
  have h2 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hπ1 : ∀ i, expProb D (fun z => z) (grpExp S true) i ≠ 0 := fun i => by
    rw [expProb_grp_true]; positivity
  have hπ0 : ∀ i, expProb D (fun z => z) (grpExp S false) i ≠ 0 := fun i => by
    rw [expProb_grp_false]; exact pow_ne_zero _ (by norm_num)
  have hinv : ∀ n : ℕ, (1 - (1 / 2 : ℝ) ^ n) / (1 / 2) ^ n = 2 ^ n - 1 := fun n => by
    rw [div_eq_iff (pow_ne_zero _ h2), sub_mul, ← mul_pow]; norm_num
  have hne : ∀ m n : ℕ, (1 / 2 : ℝ) ^ m * (1 / 2) ^ n ≠ 0 := fun m n =>
    mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h2)
  refine ⟨var_htExp_decomp D _ _ _ μ (exposureSpec_of_respects hμ), ?_, ?_, ?_⟩
  · rw [var_hatY D _ _ a hπ1]
    congr 2
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [expProb_grp_true, hinv]
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [expProb_grp_true, expProb_grp_true, jointProb_grp_true_true, sub_div,
        pow_div_pow_union _ h2, div_self (hne _ _)]
      norm_num
  · rw [var_hatY D _ _ b hπ0]
    congr 2
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [expProb_grp_false, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hinv]
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [expProb_grp_false, expProb_grp_false, jointProb_grp_false_false,
        show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_div, pow_div_pow_union _ h2,
        div_self (hne _ _)]
      norm_num
  · rw [cov_hatY D _ _ _ a b (fun i z h => by
      have := (h.1 i (hS i)).symm.trans (h.2 i (hS i)); exact Bool.noConfusion this) hπ1 hπ0]
    have hterm : ∀ i j, (jointProb D (fun z => z) (grpExp S true) (grpExp S false) i j
        - expProb D (fun z => z) (grpExp S true) i * expProb D (fun z => z) (grpExp S false) j)
        / (expProb D (fun z => z) (grpExp S true) i * expProb D (fun z => z) (grpExp S false) j)
        * a i * b j = -((if Disjoint (S i) (S j) then 0 else 1) * a i * b j) := fun i j => by
      rw [expProb_grp_true, expProb_grp_false, jointProb_grp_true_false]
      split_ifs
      · rw [sub_self, zero_div]; ring
      · rw [zero_sub, neg_div, div_self (mul_ne_zero (pow_ne_zero _ h2)
          (pow_ne_zero _ (by norm_num)))]; ring
    simp only [hterm, Finset.sum_neg_distrib]
    ring

/-- With [every outcome equal to `c`](hyp:c), the variance under the Bernoulli design is
`(2c²/N²) ∑ᵢ ∑ⱼ (2^{|Sᵢ∩Sⱼ|} − 1(Sᵢ ∩ Sⱼ = ∅))` ([the formula](goal)) for [any groups](hyp:S). -/
theorem var_htGrp_const (S : U → Finset U) (c : ℝ) :
    (bd U).Var (htExp (bd U) (fun z => z) (grpExp S true) (grpExp S false) fun _ _ => c)
      = 2 * c ^ 2 / (Fintype.card U : ℝ) ^ 2 * ∑ i, ∑ j,
          ((2 : ℝ) ^ (S i ∩ S j).card - if Disjoint (S i) (S j) then 1 else 0) := by
  rw [var_htGrp_bernoulli (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) S _ fun _ _ _ _ => rfl]
  simp only [Finset.mul_sum, show (1 : ℝ) / (1 / 2) = 2 by norm_num,
    show (1 : ℝ) / (1 - 1 / 2) = 2 by norm_num]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- The [paper's `h_N` for one graph](goal): `(2C²/N²) ∑ᵢ ∑ⱼ (2^{|Sᵢ∩Sⱼ|} − 1(Sᵢ∩Sⱼ = ∅))` for
[groups](hyp:S) and [a level](hyp:C). -/
noncomputable def hGrp (S : U → Finset U) (C : ℝ) : ℝ :=
  2 * C ^ 2 / (Fintype.card U : ℝ) ^ 2 * ∑ i, ∑ j,
    ((2 : ℝ) ^ (S i ∩ S j).card - if Disjoint (S i) (S j) then 1 else 0)

/-- **The appendix sandwich `h_N(K) ≤ Var ≤ h_N(M)`** for [groups](hyp:S), [a schedule that
respects them](hyp:hμ) with [`Y(A)`, `Y(B)` in `[K, M]`, `K ≥ 0`](hyp:hK,hA,hB): [the
variance](goal) lies between the constant-outcome variances at `K` and at `M`. -/
theorem hGrp_le_var_le (S : U → Finset U) (μ : U → (U → Bool) → ℝ) (hμ : RespectsGroups S μ)
    {K M : ℝ} (hK : 0 ≤ K)
    (hA : ∀ i, K ≤ μ i (fun _ => true) ∧ μ i (fun _ => true) ≤ M)
    (hB : ∀ i, K ≤ μ i (fun _ => false) ∧ μ i (fun _ => false) ≤ M) :
    hGrp S K ≤ (bd U).Var (htExp (bd U) (fun z => z) (grpExp S true) (grpExp S false) μ) ∧
      (bd U).Var (htExp (bd U) (fun z => z) (grpExp S true) (grpExp S false) μ) ≤ hGrp S M := by
  rw [var_htGrp_bernoulli (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) S μ hμ]
  have hform : ∀ C : ℝ, hGrp S C = (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ i, ∑ j,
      (C * C * ((1 / (1 / 2 : ℝ)) ^ (S i ∩ S j).card - 1)
        + C * C * ((1 / (1 - 1 / 2 : ℝ)) ^ (S i ∩ S j).card - 1)
        + (C * C + C * C) * (if Disjoint (S i) (S j) then 0 else 1)) := fun C => by
    unfold hGrp
    simp only [Finset.mul_sum, show (1 : ℝ) / (1 / 2) = 2 by norm_num,
      show (1 : ℝ) / (1 - 1 / 2) = 2 by norm_num]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [hform, hform]
  have hN : 0 ≤ (1 / (Fintype.card U : ℝ)) ^ 2 := sq_nonneg _
  have hc : ∀ n : ℕ, 0 ≤ (1 / (1 / 2 : ℝ)) ^ n - 1 := fun n => by
    rw [show (1 / (1 / 2 : ℝ)) = 2 by norm_num]; linarith [one_le_pow₀ (M₀ := ℝ) (a := 2)
      (by norm_num) (n := n)]
  have hc' : ∀ n : ℕ, 0 ≤ (1 / (1 - 1 / 2 : ℝ)) ^ n - 1 := fun n => by
    rw [show (1 / (1 - 1 / 2 : ℝ)) = 2 by
      norm_num]; linarith [one_le_pow₀ (M₀ := ℝ) (a := 2) (by norm_num) (n := n)]
  have hd : ∀ i j, 0 ≤ (if Disjoint (S i) (S j) then (0 : ℝ) else 1) := fun i j => by
    split_ifs <;> norm_num
  constructor <;> refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => ?_) hN
  · have e1 : K * K ≤ μ i (fun _ => true) * μ j (fun _ => true) :=
      mul_le_mul (hA i).1 (hA j).1 hK (hK.trans (hA i).1)
    have e2 : K * K ≤ μ i (fun _ => false) * μ j (fun _ => false) :=
      mul_le_mul (hB i).1 (hB j).1 hK (hK.trans (hB i).1)
    have e3 : K * K ≤ μ i (fun _ => true) * μ j (fun _ => false) :=
      mul_le_mul (hA i).1 (hB j).1 hK (hK.trans (hA i).1)
    have e4 : K * K ≤ μ i (fun _ => false) * μ j (fun _ => true) :=
      mul_le_mul (hB i).1 (hA j).1 hK (hK.trans (hB i).1)
    have f1 := mul_le_mul_of_nonneg_right e1 (hc (S i ∩ S j).card)
    have f2 := mul_le_mul_of_nonneg_right e2 (hc' (S i ∩ S j).card)
    have f3 := mul_le_mul_of_nonneg_right (add_le_add e3 e4) (hd i j)
    linarith
  · have e1 : μ i (fun _ => true) * μ j (fun _ => true) ≤ M * M :=
      mul_le_mul (hA i).2 (hA j).2 (hK.trans (hA j).1) (hK.trans ((hA i).1.trans (hA i).2))
    have e2 : μ i (fun _ => false) * μ j (fun _ => false) ≤ M * M :=
      mul_le_mul (hB i).2 (hB j).2 (hK.trans (hB j).1) (hK.trans ((hB i).1.trans (hB i).2))
    have e3 : μ i (fun _ => true) * μ j (fun _ => false) ≤ M * M :=
      mul_le_mul (hA i).2 (hB j).2 (hK.trans (hB j).1) (hK.trans ((hA i).1.trans (hA i).2))
    have e4 : μ i (fun _ => false) * μ j (fun _ => true) ≤ M * M :=
      mul_le_mul (hB i).2 (hA j).2 (hK.trans (hA j).1) (hK.trans ((hB i).1.trans (hB i).2))
    have f1 := mul_le_mul_of_nonneg_right e1 (hc (S i ∩ S j).card)
    have f2 := mul_le_mul_of_nonneg_right e2 (hc' (S i ∩ S j).card)
    have f3 := mul_le_mul_of_nonneg_right (add_le_add e3 e4) (hd i j)
    linarith

end Variance

/-! ### Example 3: Erdős–Rényi networks -/

section Example3

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The [closed form of `E_G h_N(C)`](goal) under `G(N, p)` (the appendix's `h_N(C, p)`),
for [a level](hyp:C), [an edge probability](hyp:p) and [a population size](hyp:N):
`2C²[2(1 + p)^{N−1}/N + ((N − 1)/N)((1 + 3p)(1 + p²)^{N−2} − (1 − p)(1 − p²)^{N−2})]`. -/
noncomputable def hER (N : ℕ) (p C : ℝ) : ℝ :=
  2 * C ^ 2 * (2 * (1 + p) ^ (N - 1) / N
    + ((N : ℝ) - 1) / N * ((1 + 3 * p) * (1 + p ^ 2) ^ (N - 2) - (1 - p) * (1 - p ^ 2) ^ (N - 2)))

/-- **Example 3, the expected variance for a constant outcome.** Under `G(N, p)` with
[`N ≥ 1`](hyp:U) and [`p ∈ [0, 1]`](hyp:hp0,hp1), and outcomes [`≡ C`](hyp:C), [the expected BD
variance of the 1-local HT estimator is `h_N(C, p)`](goal) — the appendix's computation, exactly. -/
theorem E_er_hGrp [Nonempty U] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (C : ℝ) :
    (design (C := Edge U) p hp0 hp1).E (fun ω => hGrp (cnb ω) C) = hER (Fintype.card U) p C := by
  unfold hGrp
  rw [FiniteDesign.E_const_mul]
  simp only [FiniteDesign.E_sum]
  have hN : (Fintype.card U : ℝ) ≠ 0 := by positivity
  have hdiag : ∀ i, (design (C := Edge U) p hp0 hp1).E (fun ω =>
      (2 : ℝ) ^ (cnb ω i ∩ cnb ω i).card - if Disjoint (cnb ω i) (cnb ω i) then 1 else 0)
      = 2 * (1 + p) ^ (Fintype.card U - 1) := fun i => by
    rw [← E_two_pow_card_cnb p hp0 hp1 i]
    refine FiniteDesign.E_congr _ fun ω => ?_
    rw [Finset.inter_self, if_neg (Finset.not_disjoint_iff.mpr ⟨i, mem_cnb_self ω i,
      mem_cnb_self ω i⟩), sub_zero]
  have hoff : ∀ i j, i ≠ j → (design (C := Edge U) p hp0 hp1).E (fun ω =>
      (2 : ℝ) ^ (cnb ω i ∩ cnb ω j).card - if Disjoint (cnb ω i) (cnb ω j) then 1 else 0)
      = (1 + 3 * p) * (1 + p ^ 2) ^ (Fintype.card U - 2)
        - (1 - p) * (1 - p ^ 2) ^ (Fintype.card U - 2) := fun i j hij => by
    rw [FiniteDesign.E_sub, E_two_pow_card_inter p hp0 hp1 hij, Pr_disjoint_cnb p hp0 hp1 hij]
  have hrow : ∀ i, ∑ j, (design (C := Edge U) p hp0 hp1).E (fun ω =>
      (2 : ℝ) ^ (cnb ω i ∩ cnb ω j).card - if Disjoint (cnb ω i) (cnb ω j) then 1 else 0)
      = 2 * (1 + p) ^ (Fintype.card U - 1) + ((Fintype.card U : ℝ) - 1) *
        ((1 + 3 * p) * (1 + p ^ 2) ^ (Fintype.card U - 2)
          - (1 - p) * (1 - p ^ 2) ^ (Fintype.card U - 2)) := fun i => by
    rw [← Finset.add_sum_erase _ _ (mem_univ i), hdiag,
      Finset.sum_congr rfl fun j hj => hoff i j (Finset.mem_erase.mp hj).1.symm,
      Finset.sum_const, Finset.card_erase_of_mem (mem_univ i), Finset.card_univ, nsmul_eq_mul,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  simp only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold hER
  field_simp

/-- **Example 3, the appendix sandwich in expectation.** Under `G(N, p)`, for [schedules that
may depend on the realized graph](hyp:μ), [each respecting 1-local interference on it](hyp:hμ),
with [`Y(A)`, `Y(B)` in `[K, M]`, `K ≥ 0`](hyp:hK,hA,hB),
[`h_N(K, p) ≤ E_G Var θ̂ ≤ h_N(M, p)`](goal). -/ theorem E_er_var_bounds [Nonempty U] (p : ℝ) (hp0 :
0 ≤ p) (hp1 : p ≤ 1)
    (μ : (Edge U → Bool) → U → (U → Bool) → ℝ) (hμ : ∀ ω, RespectsGroups (cnb ω) (μ ω))
    {K M : ℝ} (hK : 0 ≤ K)
    (hA : ∀ ω i, K ≤ μ ω i (fun _ => true) ∧ μ ω i (fun _ => true) ≤ M)
    (hB : ∀ ω i, K ≤ μ ω i (fun _ => false) ∧ μ ω i (fun _ => false) ≤ M) :
    hER (Fintype.card U) p K ≤ (design (C := Edge U) p hp0 hp1).E (fun ω => (bd U).Var
        (htExp (bd U) (fun z => z) (grpExp (cnb ω) true) (grpExp (cnb ω) false) (μ ω))) ∧
      (design (C := Edge U) p hp0 hp1).E (fun ω => (bd U).Var
        (htExp (bd U) (fun z => z) (grpExp (cnb ω) true) (grpExp (cnb ω) false) (μ ω)))
        ≤ hER (Fintype.card U) p M := by
  rw [← E_er_hGrp p hp0 hp1 K, ← E_er_hGrp p hp0 hp1 M]
  exact ⟨FiniteDesign.E_mono _ fun ω => (hGrp_le_var_le _ _ (hμ ω) hK (hA ω) (hB ω)).1,
    FiniteDesign.E_mono _ fun ω => (hGrp_le_var_le _ _ (hμ ω) hK (hA ω) (hB ω)).2⟩

/-- The pair term of `h_N` is nonnegative. -/
lemma pair_term_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    0 ≤ (1 + 3 * p) * (1 + p ^ 2) ^ n - (1 - p) * (1 - p ^ 2) ^ n := by
  have h1 : 1 ≤ (1 + 3 * p) * (1 + p ^ 2) ^ n :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by nlinarith))
  have h2 : (1 - p) * (1 - p ^ 2) ^ n ≤ 1 :=
    mul_le_one₀ (by linarith) (pow_nonneg (by nlinarith) n)
      (pow_le_one₀ (by nlinarith) (by nlinarith))
  linarith

/-- `h_N(C, p) ≥ 4C²(1 + p)^{N−1}/N`. -/
lemma hER_ge (N : ℕ) (hN : 1 ≤ N) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (C : ℝ) :
    4 * C ^ 2 * (1 + p) ^ (N - 1) / N ≤ hER N p C := by
  unfold hER
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < N := by linarith
  have ht := pair_term_nonneg p hp0 hp1 (N - 2)
  have hf : 0 ≤ ((N : ℝ) - 1) / N := div_nonneg (by linarith) hpos.le
  have := mul_nonneg hf ht
  have hC : 0 ≤ 2 * C ^ 2 := by positivity
  have := mul_nonneg hC this
  rw [show 4 * C ^ 2 * (1 + p) ^ (N - 1) / N = 2 * C ^ 2 * (2 * (1 + p) ^ (N - 1) / N) by ring]
  nlinarith

/-- `(1 + 1/√N)^{N−1} ≥ e^{√N − 1}`, from `log(1 + t) ≥ t/(1 + t)`. -/
lemma one_add_inv_sqrt_pow_ge (N : ℕ) (hN : 1 ≤ N) :
    Real.exp (Real.sqrt N - 1) ≤ (1 + 1 / Real.sqrt N) ^ (N - 1) := by
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  have hss : Real.sqrt N ^ 2 = N := Real.sq_sqrt (by positivity)
  have ht : 0 < 1 + 1 / Real.sqrt N := by positivity
  rw [← Real.exp_log (pow_pos ht _), Real.exp_le_exp, Real.log_pow]
  have hlog := Real.one_sub_inv_le_log_of_pos ht
  have hinv : 1 - (1 + 1 / Real.sqrt N)⁻¹ = 1 / (Real.sqrt N + 1) := by
    have h1 : 1 + 1 / Real.sqrt N = (Real.sqrt N + 1) / Real.sqrt N := by
      rw [add_div, div_self hs.ne']
    rw [h1, inv_div, eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
    ring
  rw [hinv] at hlog
  have hN1 : ((N - 1 : ℕ) : ℝ) = Real.sqrt N ^ 2 - 1 := by
    rw [Nat.cast_sub hN, hss, Nat.cast_one]
  rw [hN1]
  have : Real.sqrt N - 1 = (Real.sqrt N ^ 2 - 1) * (1 / (Real.sqrt N + 1)) := by
    rw [mul_one_div, eq_div_iff (by positivity)]; ring
  rw [this]
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  exact mul_le_mul_of_nonneg_left hlog (by rw [hss]; linarith)

/-- **Example 3, dense case, corrected.** Under `G(N, p)` with [`p ≥ 1/√N`](hyp:hp), for
[schedules respecting 1-local interference on each graph](hyp:hμ) with [outcomes in `[K, M]`,
`K ≥ 0`](hyp:hK,hA,hB), [`E_G Var θ̂ ≥ 4K²(1 + p)^{N−1}/N ≥ 4K² e^{√N − 1}/N`](goal). The paper
has `e^{(N−1)/√N}` in place of `e^{√N − 1}`, which is false (`E_var_htExp_printed_dense_fails`). -/
theorem E_var_htExp_ge_dense [Nonempty U] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp : 1 / Real.sqrt (Fintype.card U) ≤ p)
    (μ : (Edge U → Bool) → U → (U → Bool) → ℝ) (hμ : ∀ ω, RespectsGroups (cnb ω) (μ ω))
    {K M : ℝ} (hK : 0 ≤ K)
    (hA : ∀ ω i, K ≤ μ ω i (fun _ => true) ∧ μ ω i (fun _ => true) ≤ M)
    (hB : ∀ ω i, K ≤ μ ω i (fun _ => false) ∧ μ ω i (fun _ => false) ≤ M) :
    4 * K ^ 2 * Real.exp (Real.sqrt (Fintype.card U) - 1) / Fintype.card U
        ≤ 4 * K ^ 2 * (1 + p) ^ (Fintype.card U - 1) / Fintype.card U ∧
      4 * K ^ 2 * (1 + p) ^ (Fintype.card U - 1) / Fintype.card U
        ≤ (design (C := Edge U) p hp0 hp1).E (fun ω => (bd U).Var
          (htExp (bd U) (fun z => z) (grpExp (cnb ω) true) (grpExp (cnb ω) false) (μ ω))) := by
  have hN : 1 ≤ Fintype.card U := Fintype.card_pos
  refine ⟨?_, (hER_ge _ hN p hp0 hp1 K).trans (E_er_var_bounds p hp0 hp1 μ hμ hK hA hB).1⟩
  have hpos : (0 : ℝ) < Fintype.card U := by exact_mod_cast hN
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hpos.le
  refine (one_add_inv_sqrt_pow_ge _ hN).trans (pow_le_pow_left₀ (by positivity) ?_ _)
  linarith


/-- For a constant outcome the variance is `hGrp`. -/
lemma var_htGrp_const_eq_hGrp (S : U → Finset U) (c : ℝ) :
    (bd U).Var (htExp (bd U) (fun z => z) (grpExp S true) (grpExp S false) fun _ _ => c)
      = hGrp S c := var_htGrp_const S c

lemma exp_35_div_6_gt : (310.3 : ℝ) < Real.exp (35 / 6) := by
  have h1 := Real.exp_one_gt_d9
  have h5 : (2.7182818283 : ℝ) ^ 5 < Real.exp 1 ^ 5 :=
    pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have hq := Real.quadratic_le_exp_of_nonneg (x := 5 / 6) (by norm_num)
  have e5 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  rw [show (35 / 6 : ℝ) = 5 + 5 / 6 by norm_num, Real.exp_add, e5]
  have : (310.3 : ℝ) < 2.7182818283 ^ 5 * (1 + 5 / 6 + (5 / 6) ^ 2 / 2) := by norm_num
  calc (310.3 : ℝ) < 2.7182818283 ^ 5 * (1 + 5 / 6 + (5 / 6) ^ 2 / 2) := this
    _ ≤ Real.exp 1 ^ 5 * Real.exp (5 / 6) :=
      mul_le_mul h5.le hq (by norm_num) (by positivity)

/-- **Example 3's dense-case bound is false.** With `N = 36` units and edge probability
`p = 1/6 = 1/√N`, [outcomes `≡ 21` satisfy 1-local interference on every graph and
`K = 20 < Y < M = 22`, yet `E_G Var θ̂ < 4e^{(N−1)/√N}K²/N`](goal), contradicting B&A's claim
`E_G Var θ̂ ≥ 4e^{(N−1)/√N}K²/N` for `p ≥ 1/√N`. -/
theorem E_var_htExp_printed_dense_fails :
    1 / Real.sqrt (Fintype.card (Fin 36)) ≤ (1 / 6 : ℝ) ∧
      (∀ ω, RespectsGroups (cnb ω) (fun (_ : Fin 36) (_ : Fin 36 → Bool) => (21 : ℝ))) ∧
      ((20 : ℝ) < 21 ∧ (21 : ℝ) < 22) ∧
      (design (C := Edge (Fin 36)) (1 / 6) (by norm_num) (by norm_num)).E (fun ω =>
          (bd (Fin 36)).Var (htExp (bd (Fin 36)) (fun z => z) (grpExp (cnb ω) true)
            (grpExp (cnb ω) false) fun _ _ => 21))
        < 4 * Real.exp ((Fintype.card (Fin 36) - 1) / Real.sqrt (Fintype.card (Fin 36)))
          * 20 ^ 2 / Fintype.card (Fin 36) := by
  have hs : Real.sqrt (Fintype.card (Fin 36)) = 6 := by
    rw [Fintype.card_fin, show ((36 : ℕ) : ℝ) = 6 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  refine ⟨le_of_eq (by rw [hs]), fun _ _ _ _ _ => rfl, by norm_num, ?_⟩
  simp only [var_htGrp_const_eq_hGrp]
  rw [E_er_hGrp, hs, Fintype.card_fin]
  have he := exp_35_div_6_gt
  rw [show ((36 : ℕ) : ℝ) - 1 = 35 by norm_num]
  have : hER 36 (1 / 6) 21 < 4 * 310.3 * 20 ^ 2 / 36 := by
    unfold hER; norm_num
  calc hER 36 (1 / 6) 21 < 4 * 310.3 * 20 ^ 2 / 36 := this
    _ ≤ 4 * Real.exp (35 / 6) * 20 ^ 2 / ((36 : ℕ) : ℝ) := by
      rw [show ((36 : ℕ) : ℝ) = 36 by norm_num]
      linarith

/-- `e^x ≤ 1 + e·x` on `[0, 1]`. -/
lemma exp_le_one_add_e_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + Real.exp 1 * x := by
  have h := Real.add_one_le_exp (-x)
  have hpos := Real.exp_pos x
  have hmul : Real.exp x * (1 - x) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h hpos.le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this; linarith
  have hle : Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.mpr hx1
  nlinarith [mul_le_mul_of_nonneg_left hle hx0]

/-- **Example 3, sparse case.** Under `G(N, p)` with [`p ≤ 1/N`](hyp:hp), for [schedules
respecting 1-local interference on each graph](hyp:hμ) with [outcomes in `[K, M]`,
`K ≥ 0`](hyp:hK,hA,hB), [`E_G Var θ̂ ≤ 41 M²/N`](goal): B&A's `O(1/N)`, with an explicit constant.
-/ theorem E_var_htExp_le_sparse [Nonempty U] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp : p ≤ 1 / Fintype.card U)
    (μ : (Edge U → Bool) → U → (U → Bool) → ℝ) (hμ : ∀ ω, RespectsGroups (cnb ω) (μ ω))
    {K M : ℝ} (hK : 0 ≤ K)
    (hA : ∀ ω i, K ≤ μ ω i (fun _ => true) ∧ μ ω i (fun _ => true) ≤ M)
    (hB : ∀ ω i, K ≤ μ ω i (fun _ => false) ∧ μ ω i (fun _ => false) ≤ M) :
    (design (C := Edge U) p hp0 hp1).E (fun ω => (bd U).Var
        (htExp (bd U) (fun z => z) (grpExp (cnb ω) true) (grpExp (cnb ω) false) (μ ω)))
      ≤ 41 * M ^ 2 / Fintype.card U := by
  refine (E_er_var_bounds p hp0 hp1 μ hμ hK hA hB).2.trans ?_
  set N := Fintype.card U
  have hN : 1 ≤ N := Fintype.card_pos
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hpN : p * N ≤ 1 := by rwa [le_div_iff₀ hNpos] at hp
  have he := Real.exp_one_lt_d9
  -- `(1 + p)^{N−1} ≤ e`
  have h1 : (1 + p) ^ (N - 1) ≤ Real.exp 1 := by
    calc (1 + p) ^ (N - 1) ≤ Real.exp p ^ (N - 1) :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp p]) _
      _ = Real.exp (((N - 1 : ℕ) : ℝ) * p) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by
          rw [Nat.cast_sub hN, Nat.cast_one]; nlinarith)
  -- the pair term
  set n := N - 2
  set x := (n : ℝ) * p ^ 2
  have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hx0 : 0 ≤ x := by positivity
  have hnN : (n : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 2
  have hpN0 : 0 ≤ p * N := by positivity
  have hsq : (p * N) ^ 2 ≤ 1 := by nlinarith
  have hxN : x * N ≤ 1 := by
    have h1' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnN (sq_nonneg p))
      hNpos.le
    have : x * N = (n : ℝ) * p ^ 2 * N := rfl
    nlinarith
  have hx1 : x ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hNr hx0]
  have hAx : (1 + p ^ 2) ^ n ≤ Real.exp x := by
    calc (1 + p ^ 2) ^ n ≤ Real.exp (p ^ 2) ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (p ^ 2)]) _
      _ = Real.exp x := by rw [← Real.exp_nat_mul]
  have hA' : (1 + p ^ 2) ^ n ≤ 1 + Real.exp 1 * x := hAx.trans (exp_le_one_add_e_mul hx0 hx1)
  have hAle : (1 + p ^ 2) ^ n ≤ Real.exp 1 := hAx.trans (Real.exp_le_exp.mpr hx1)
  have hB' : 1 - x ≤ (1 - p ^ 2) ^ n := by
    have := one_add_mul_le_pow (a := -p ^ 2) (by nlinarith) n
    rw [← sub_eq_add_neg] at this
    have hx : (n : ℝ) * -p ^ 2 = -x := by simp only [x]; ring
    linarith
  have hBle : (1 - p ^ 2) ^ n ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
  have hQ : (1 + 3 * p) * (1 + p ^ 2) ^ n - (1 - p) * (1 - p ^ 2) ^ n
      ≤ (Real.exp 1 + 1) * x + 4 * p * Real.exp 1 := by
    have g1 := mul_le_mul_of_nonneg_left hAle (by linarith : (0 : ℝ) ≤ 3 * p)
    have g2 := mul_le_mul_of_nonneg_left hBle hp0
    have g3 := mul_le_mul_of_nonneg_left he1 hp0
    nlinarith
  have hQ0 := pair_term_nonneg p hp0 hp1 n
  have hQN : ((1 + 3 * p) * (1 + p ^ 2) ^ n - (1 - p) * (1 - p ^ 2) ^ n) * N
      ≤ 5 * Real.exp 1 + 1 := by
    have g1 := mul_le_mul_of_nonneg_right hQ hNpos.le
    have g2 := mul_le_mul_of_nonneg_left hxN (by linarith : (0 : ℝ) ≤ Real.exp 1 + 1)
    have g3 := mul_le_mul_of_nonneg_left hpN (by linarith : (0 : ℝ) ≤ 4 * Real.exp 1)
    nlinarith
  unfold hER
  rw [le_div_iff₀ hNpos]
  have hfrac : ((N : ℝ) - 1) / N ≤ 1 := by rw [div_le_one hNpos]; linarith
  have hM : 0 ≤ M ^ 2 := sq_nonneg M
  have key : (2 * (1 + p) ^ (N - 1) / N + ((N : ℝ) - 1) / N *
      ((1 + 3 * p) * (1 + p ^ 2) ^ n - (1 - p) * (1 - p ^ 2) ^ n)) * N ≤ 20.5 := by
    rw [add_mul, div_mul_cancel₀ _ hNpos.ne', mul_assoc]
    have := mul_le_mul hfrac hQN (mul_nonneg hQ0 hNpos.le) zero_le_one
    linarith
  have := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 2 * M ^ 2)
  nlinarith

end Example3

/-! ### §4.3: effective treatments and informative sets -/

section Informative

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The [informative set](goal) of `Yᵢ(Z)` for [reference group `s`](hyp:s) under [a
design](hyp:D): the assignments with the same effective treatment `Z_s` and positive probability
(B&A §4.2). -/
noncomputable def infoSet (D : FiniteDesign (U → Bool)) (s : Finset U) (z : U → Bool) :
    Finset (U → Bool) :=
  univ.filter fun z' => (∀ j ∈ s, z' j = z j) ∧ D.p z' ≠ 0

/-- The [effective treatments](goal) of [reference group `s`](hyp:s): the distinct restrictions
`Z_s`. -/
def effTreat (s : Finset U) : Finset (s → Bool) := univ.image fun z : U → Bool => fun j : s => z j

/-- `Eᵢ = 2^{|Gᵢ|}` for [a reference group](hyp:s) ([the count](goal)). -/
theorem card_effective (s : Finset U) : (effTreat s).card = 2 ^ s.card := by
  have : effTreat s = univ := Finset.eq_univ_of_forall fun w => Finset.mem_image.mpr
    ⟨fun j => if h : j ∈ s then w ⟨j, h⟩ else false, mem_univ _, funext fun j => by simp⟩
  rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

/-- Under the Bernoulli design [the informative set has `2^{N − |Gᵢ|}` elements](goal), for [a
reference group](hyp:s) and [an assignment](hyp:z). -/
theorem card_informative (s : Finset U) (z : U → Bool) :
    (infoSet (bd U) s z).card = 2 ^ (Fintype.card U - s.card) := by
  have : infoSet (bd U) s z = Fintype.piFinset fun j => if j ∈ s then {z j} else univ := by
    ext z'
    simp only [infoSet, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, bd_p_ne,
      ne_eq, not_false_eq_true, and_true]
    exact ⟨fun h j => by by_cases hj : j ∈ s <;> simp [hj, h j], fun h j hj => by
      simpa [hj] using h j⟩
  rw [this, Fintype.card_piFinset]
  rw [show (∏ j, (if j ∈ s then ({z j} : Finset Bool) else univ).card)
      = ∏ j, (if j ∈ s then 1 else 2) from Finset.prod_congr rfl fun j _ => by
        split_ifs <;> simp]
  have hc := Finset.card_filter_add_card_filter_not (s := (univ : Finset U))
    (fun j => j ∈ s)
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ] at hc
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  omega

/-- **B&A eq. (5): `Fᵢ = 1/Eᵢ` under the Bernoulli design.** For [any reference
group](hyp:s) and [assignment](hyp:z), [the fraction of informative assignments is the reciprocal
of the number of effective treatments](goal). -/
theorem fraction_informative (s : Finset U) (z : U → Bool) :
    ((infoSet (bd U) s z).card : ℝ) / 2 ^ Fintype.card U = 1 / (effTreat s).card := by
  rw [card_informative, card_effective]
  have hs : s.card ≤ Fintype.card U := Finset.card_le_univ s
  push_cast
  rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add,
    Nat.sub_add_cancel hs]

/-- **Table 2's expectations.** Under `G(N, p)` with 1-local interference (`Gᵢ = N̄(i)`), [for
unit `i`](hyp:i), [`E_G Eᵢ = 2(1 + p)^{N−1}`](goal). -/
theorem E_er_effective (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : U) :
    (design (C := Edge U) p hp0 hp1).E (fun ω => ((effTreat (cnb ω i)).card : ℝ))
      = 2 * (1 + p) ^ (Fintype.card U - 1) := by
  simp only [card_effective, Nat.cast_pow, Nat.cast_ofNat]
  exact E_two_pow_card_cnb p hp0 hp1 i

/-- **Table 2's expectations.** Under `G(N, p)` with 1-local interference, [for unit `i` and any
assignment `z`](hyp:i,z), [`E_G Fᵢ = (1 − p/2)^{N−1}/2`](goal). -/
theorem E_er_fraction (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : U) (z : U → Bool) :
    (design (C := Edge U) p hp0 hp1).E
        (fun ω => ((infoSet (bd U) (cnb ω i) z).card : ℝ) / 2 ^ Fintype.card U)
      = (1 / 2) * (1 - p / 2) ^ (Fintype.card U - 1) := by
  simp only [fraction_informative, card_effective, Nat.cast_pow, Nat.cast_ofNat, ← one_div_pow]
  exact E_half_pow_card_cnb p hp0 hp1 i

end Informative

end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib

@[deprecated (since := "2026-12-13")] alias basse_airoldi_prop2 := var_htExp_grpExp_eq
@[deprecated (since := "2026-12-13")] alias example3_dense_corrected := E_var_htExp_ge_dense
@[deprecated (since := "2026-12-13")]
alias example3_dense_counterexample := E_var_htExp_printed_dense_fails
@[deprecated (since := "2026-12-13")] alias example3_sparse := E_var_htExp_le_sparse

end ExperimentLib
