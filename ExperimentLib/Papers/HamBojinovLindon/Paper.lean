/-
Index of Ham, Lindon, Tingley & Bojinov, "Design-Based Confidence Sequences: A General Approach
to Risk Mitigation in Panel Experiments" (arXiv:2210.08639v4, 20 Aug 2026), by the paper's
numbering. v4 lists the authors as Ham, Lindon, Tingley and Bojinov; the arXiv listing orders
them Ham, Bojinov, Lindon, Tingley. Definitions, assumptions and examples are numbered within
sections; theorems and lemmas share one counter per section (Lemma 3.1, Theorem 3.2; Theorem 4.1,
Lemma 4.2, Theorem 4.3); equations run (1)–(17). Appendix C adds Theorem C.1 and Example C.1, and
Appendix F derives the choice of `η`. `docs/notes/ham-bojinov-lindon-proof-check.md` gives the
verdicts.

Not formalized:
* Theorem 4.1, Lemma 4.2, Theorems 4.3, 5.1 and 5.2: asymptotic confidence sequences in the sense
  of Definition 4.1. Their proofs rest on a strong approximation of martingales by Gaussian sums
  (Strassen 1967, via Waudby-Smith et al. 2021) and on martingale strong laws, which Mathlib does
  not have. The exact pieces are proved: the Gaussian-mixture closed form and eq. (14)
  (`Gaussian.lean`), the reduction of Theorem 5.1 to shifted outcomes (`Setting.lean`), the
  panel counterexample to the stacking step (`Panel.lean`), and the repaired Step 3 of
  Theorem 4.1, relative consistency of `S_t` (`RelativeConsistency.lean`).
* Definition 4.1, Assumptions 4.1 to 4.4, 5.1 and 5.2, Definition 4.2: the asymptotic framework.
* Examples 4.1, 5.1, A.1 and C.1: simulations.
* Kummer's function `₁F₁` and the incomplete gamma function `Γ(δ, δ)`, which Mathlib lacks:
  Theorem 3.2's `V_t` is kept as the gamma-mixture integral (`VFun`), whose integrand is proved
  equal to Euler's integral for `₁F₁` (`VFun_eq_kummer`).

Fan, Grama & Liu's inequality, the only cited inequality the exact results need, is proved
(`Fan.lean`), not assumed.
-/
module

public import ExperimentLib.Papers.HamBojinovLindon.GammaCounterexamples
public import ExperimentLib.Papers.HamBojinovLindon.Gaussian
public import ExperimentLib.Papers.HamBojinovLindon.Eta
public import ExperimentLib.Papers.HamBojinovLindon.Panel
public import ExperimentLib.Papers.HamBojinovLindon.RelativeConsistency
public import ExperimentLib.Papers.HamBojinovLindon.WitnessApplied
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace HamBojinovLindon
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title :=
    "Design-Based Confidence Sequences: A General Approach to Risk Mitigation in Panel Experiments"
  authors := ["Dae Woong Ham", "Michael Lindon", "Martin Tingley", "Iavor Bojinov"]
  arxiv := "2210.08639"
  arxivVersion := 4
  venue := some "Management Science"
  doi := some "10.1287/mnsc.2024.08235"
  license := "arXiv non-exclusive distribution license 1.0"
  formalPapers := .ineligible
  linear := ["JRN-674"]
  note := "docs/notes/ham-bojinov-lindon-proof-check.md"
  folders := ["ExperimentLib/Papers/HamBojinovLindon"]

/-! ### Section 2: setting, the IPW estimator and Theorem 2.1 -/

/-- Definition 2.1: the contemporaneous effect `τ_t = Y_t(w^obs_{1:(t−1)}, 1) −
Y_t(w^obs_{1:(t−1)}, 0)`. -/
@[paper_result "Definition 2.1" (verdict := asStated)]
alias def_2_1 := SeqDesign.tau

/-- Eq. (3) as printed is a tautology (`1{W_{1:t} = w^obs_{1:t}} = 1` by the definition of
`w^obs`); the intended `Y_t = Σ_w 1{W_{1:t} = w} Y_t(w)` is the definition. -/
@[paper_result "Equation (3)" (verdict := asStated) (severity := nit)]
alias eq_3 := SeqDesign.Yobs

/-- Assumption 2.1, lower half: `ε ≤ p_{t|t−1}(1)` (non-strict, so slightly more general). -/
@[paper_result "Assumption 2.1" (verdict := asStated)]
alias assumption_2_1_lower := SeqDesign.p_ge
/-- Assumption 2.1, upper half: `p_{t|t−1}(1) ≤ 1 − ε`. -/
@[paper_result "Assumption 2.1" (verdict := asStated)]
alias assumption_2_1_upper := SeqDesign.p_le

/-- Eq. (4): `τ̂ = 1{W = 1}Y/p − 1{W = 0}Y/(1 − p)`. -/
@[paper_result "Equation (4)" (verdict := asStated)]
alias eq_4 := SeqDesign.tauHat_eq_paper

/-- Eq. (5): `σ̂² = 1{W = 1}Y²/p² + 1{W = 0}Y²/(1 − p)²`. -/
@[paper_result "Equation (5)" (verdict := asStated)]
alias eq_5 := SeqDesign.sigmaHatSq_eq_paper

/-- Theorem 2.1: `E(τ̂_t | F_{t−1}) = τ_t`. True; Appendix B's AM–GM step is misapplied. -/
@[paper_result "Theorem 2.1" (verdict := asStated) (severity := minor)]
alias thm_2_1_unbiased := SeqDesign.condExp_tauHat
/-- Theorem 2.1 as printed averages over `t` but keeps `τ_t` on the right; the average of the
conditional means is the running mean `τ̄_T`. -/
@[paper_result "Theorem 2.1" (verdict := asStated) (severity := minor)]
alias thm_2_1_average := SeqDesign.avg_condExp_tauHat
/-- Theorem 2.1: `σ̂²` is conditionally unbiased for `σ² = Y(1)²/p + Y(0)²/(1 − p)`. -/
@[paper_result "Theorem 2.1" (verdict := asStated) (severity := minor)]
alias thm_2_1_sigma := SeqDesign.condExp_sigmaHatSq
/-- Theorem 2.1: the exact conditional variance is `(Y(1)(1 − p) + Y(0)p)²/(p(1 − p))`. -/
@[paper_result "Theorem 2.1" (verdict := asStated) (severity := minor)]
alias thm_2_1_variance := SeqDesign.condVar_tauHat
/-- Theorem 2.1: `Var + τ² = σ²`, so the gap in the variance bound is `τ²`. -/
@[paper_result "Theorem 2.1" (verdict := asStated) (severity := minor)]
alias thm_2_1_gap := SeqDesign.condVar_add_tau_sq
/-- Theorem 2.1: `Var(τ̂ | F) ≤ E(σ̂² | F)`. -/
@[paper_result "Theorem 2.1" (verdict := asStated) (severity := minor)]
alias thm_2_1_bound := SeqDesign.condVar_tauHat_le
/-- Appendix B applies `a² + b² ≥ 2ab` with `a = p₀Y(1)`, `b = p₁Y(0)`, which bounds the variance by
`2p₀Y(1)²/p₁ + 2p₁Y(0)²/p₀`, not `σ²`: at `p₁ = 1/10`, `Y = (1, 0)` that is `18`, while
`σ² = 10` and the variance is `9`. -/
@[paper_result "Theorem 2.1" (verdict := asStated) (severity := minor)]
alias thm_2_1_appB_slip := SeqDesign.appB_amgm_slip
/-- With `a = Y(1)`, `b = Y(0)` the AM–GM step gives `σ²`. -/
@[paper_result "Theorem 2.1" (verdict := asStated) (severity := minor)]
alias thm_2_1_amgm := SeqDesign.amgm_correct

/-- Assumption 2.2 bounds the outcomes only in `limsup`, too weak for the exact Theorems 3.2 and
C.1; the formalization assumes the bound at every time, `|τ̂| ≤ m` (`Bounded`). -/
@[paper_result "Assumption 2.2" (verdict := corrected) (severity := minor)]
alias assumption_2_2 := SeqDesign.Bounded
/-- Assumption 2.2 with the bound at every time and `p_min ≤ p ≤ 1 − p_min` gives `Bounded`
with `m = M/p_min`. -/
@[paper_result "Assumption 2.2" (verdict := corrected) (severity := minor)]
alias assumption_2_2_sup := SeqDesign.bounded_of_paper
/-- Under the `limsup` bound Theorem C.1 misses with probability `1/2 > α`. -/
@[paper_result "Assumption 2.2" (verdict := corrected) (severity := minor)]
alias assumption_2_2_limsup_C1 := fanWidth_limsup_counterexample
/-- Under the `limsup` bound Theorem 3.2 misses with probability `1/2 > α`. -/
@[paper_result "Assumption 2.2" (verdict := corrected) (severity := minor)]
alias assumption_2_2_limsup_3_2 := gammaMixture_limsup_counterexample

/-! ### Section 3 and Appendix D: the exact gamma-mixture confidence sequence -/

/-- Lemma 3.1 (Ville): `P(∃ t, M_t ≥ 1/α) ≤ α` for a nonnegative supermartingale with
`E M_0 ≤ 1`; the library's `ville_prob` with `c = 1/α`. -/
@[paper_result "Lemma 3.1" (verdict := specialization)]
alias lemma_3_1 := Probability.Martingale.ville_prob

/-- Eq. (13): `exp(λA_t + B_t(λ + log(1 − λ)))` is a supermartingale for `λ ∈ [0, 1)` (via Fan's
inequality); the printed `A_t` sums `τ̂_{t|t−1} − τ_t` over `j`. -/
@[paper_result "Equation (13)" (verdict := asStated) (severity := nit)]
alias eq_13 := SeqDesign.fanProc_supermartingale

/-- Theorem 3.2 corrected: with `V_t(c) = ∫ f(λ) exp(λ(Σ τ̂ − tc)/m + ψ(λ)S_t/m²) dλ`, the truth is
rejected from below or above (negated outcomes) at some `t` with probability at most `α`. As
printed, `L_t` is an infimum over the rejection set and `U_t` mirrors by `τ ↦ 1 − τ`. -/
@[paper_result "Theorem 3.2" (verdict := corrected) (severity := moderate)]
alias thm_3_2 := SeqDesign.measure_exists_VFun_ge_or_neg_le
/-- Theorem 3.2, lower side: `P(∃ t ≥ 1, V_t(τ̄_t) ≥ 2/α) ≤ α/2`. -/
@[paper_result "Theorem 3.2" (verdict := corrected) (severity := moderate)]
alias thm_3_2_lower := SeqDesign.measure_exists_VFun_ge_le
/-- Theorem 3.2 as printed fails: on every path, `{c : V_t(c) ≥ 2/α}` is unbounded below (the
printed `L_t = −∞`), and the mirrored `1 − inf{c : V_t(c) < 2/α}` is below `τ̄_t = 2`. -/
@[paper_result "Theorem 3.2" (verdict := corrected) (severity := moderate)]
alias thm_3_2_mirror_counterexample := mirrorDesign_upper_limit_fails
/-- The deterministic core of the mirror counterexample (`δ = 1`, `m = 2`, `t = ⌈500/α⌉`). -/
@[paper_result "Theorem 3.2" (verdict := corrected) (severity := moderate)]
alias thm_3_2_mirror_core := Vmir_counterexample
/-- Under Assumption 2.2's `limsup` bound even the corrected sequence misses with probability
`1/2 > α`. -/
@[paper_result "Theorem 3.2" (verdict := corrected) (severity := moderate)]
alias thm_3_2_limsup := gammaMixture_limsup_counterexample
/-- Appendix D: the gamma mixture of the Fan supermartingales is a supermartingale starting at
`1`. -/
@[paper_result "Theorem 3.2" (verdict := corrected) (severity := moderate)]
alias thm_3_2_supermartingale := SeqDesign.gammaMix_supermartingale
/-- Appendix D: at `t ≥ 1` the mixture equals `V_t(τ̄_t)`. -/
@[paper_result "Theorem 3.2" (verdict := corrected) (severity := moderate)]
alias thm_3_2_mixture_eq := SeqDesign.gammaMix_eq_VFun
/-- Appendix D: Fubini for a mixture of supermartingales. -/
@[paper_result "Theorem 3.2" (verdict := corrected) (severity := moderate)]
alias thm_3_2_fubini := Probability.Martingale.mixture_supermartingale
/-- Appendix D: the truncated gamma density integrates to `1` on `(0, 1)` for every `δ > 0`
(the printed `δ ≥ 0` includes `δ = 0`, where it is undefined). -/
@[paper_result "Theorem 3.2" (verdict := corrected) (severity := moderate)]
alias thm_3_2_density := integral_gammaDensity
/-- Appendix D's integrand identity: `V_t` is `(δ^δe^{−δ}/γ(δ,δ)) ∫ e^{λ(A+B+δ)}(1 − λ)^{B+δ−1}`,
whose integral is `₁F₁(1; B + δ + 1; A + B + δ)/(B + δ)`. -/
@[paper_result "Theorem 3.2" (verdict := corrected) (severity := moderate)]
alias thm_3_2_kummer := VFun_eq_kummer
/-- `V_t(c)` is antitone in `c`, so `{c : V_t(c) < 2/α}` is an up-set bounded below by `L'_t`. -/
@[paper_result "Theorem 3.2" (verdict := corrected) (severity := moderate)]
alias thm_3_2_antitone := VFun_antitone

/-! ### Appendix C: the closed-form exact confidence sequence -/

/-- Theorem C.1 corrected: with `|τ̂| ≤ m` at every time, `(1/t)Σ τ̂ ± (m(m + 1)log(2/α) +
S_t c_m)/t` covers `τ̄_t` for all `t` with probability `≥ 1 − α`. -/
@[paper_result "Theorem C.1" (verdict := corrected) (severity := minor)]
alias thm_C1 := SeqDesign.measure_fanWidth_div_le_abs_mean_le
/-- Theorem C.1 for the sums: `P(∃ t, |Σ(τ̂ − τ)| ≥ m(m + 1)log(2/α) + S_t c_m) ≤ α`. -/
@[paper_result "Theorem C.1" (verdict := corrected) (severity := minor)]
alias thm_C1_sum := SeqDesign.measure_fanWidth_le_abs_devSum_le
/-- Theorem C.1, one side, `≤ α/2`. -/
@[paper_result "Theorem C.1" (verdict := corrected) (severity := minor)]
alias thm_C1_upper := SeqDesign.measure_fanWidth_le_devSum_le
/-- Theorem C.1 fails under Assumption 2.2 as printed: outcomes bounded by `1` after `t = 1`,
`p ≡ 1/2`, and the sequence misses at `t = 1` with probability `1/2 > α`. -/
@[paper_result "Theorem C.1" (verdict := corrected) (severity := minor)]
alias thm_C1_limsup := fanWidth_limsup_counterexample
/-- Fan, Grama & Liu's inequality `exp(λκ + κ²ψ(λ)) ≤ 1 + λκ` for `κ ≥ −1`, proved. -/
@[paper_result "Theorem C.1" (verdict := corrected) (severity := minor)]
alias thm_C1_fan := Probability.fan_inequality
/-- The two-point form of Fan's inequality used for one step of the supermartingale. -/
@[paper_result "Theorem C.1" (verdict := corrected) (severity := minor)]
alias thm_C1_fan_step := Probability.fan_two_point

/-! ### Section 4: asymptotic confidence sequences -/

/-- Eq. (7): `σ²_{t|t−1} = Y(1)²/p + Y(0)²/(1 − p)`. -/
@[paper_result "Equation (7)" (verdict := asStated)]
alias eq_7 := SeqDesign.sigmaSq

/-- Theorem 4.1 is asymptotic; substitute: Step 1's Gaussian-mixture closed form
`(1 + η²V)^{−1/2} exp(η²L²/(2(1 + η²V)))`. Step 3's martingale-difference claim is wrong and its
Kronecker argument gives an absolute, not a relative, error; a martingale strong law repairs it. -/
@[paper_result "Theorem 4.1" (verdict := notFormalized) (severity := moderate)]
alias thm_4_1_step_1 := Statistics.Sequential.gauss_mixture_closed_form
/-- Theorem 4.1, substitute: the mixture is below `1/α` iff the running mean is inside the printed
half-width. -/
@[paper_result "Theorem 4.1" (verdict := notFormalized) (severity := moderate)]
alias thm_4_1_boundary := gauss_boundary_iff
/-- Theorem 4.1, substitute: Step 3 repaired. Under the outcome bound, almost surely, if
`S̃_t → ∞` (Assumption 4.1) then `(S_t − S̃_t)/S̃_t → 0`, from PaperLib's Lai–Wei growth estimate
for bounded martingale differences with a predictable multiplier. -/
@[paper_result "Theorem 4.1" (verdict := notFormalized) (severity := moderate)]
alias thm_4_1_step_3_repair := SeqDesign.ae_tendsto_S_sub_Stilde_div
/-- Theorem 4.1, substitute: the rate behind the repair, `S_t − S̃_t = O((1 + S̃_t)^{3/4})`
almost surely. -/
@[paper_result "Theorem 4.1" (verdict := notFormalized) (severity := moderate)]
alias thm_4_1_step_3_rate := SeqDesign.ae_isBigO_S_sub_Stilde

/-- Eq. (14): `M_t < 1/α` iff `|L_t/t| < √(((tσ̄²η² + 1)/(t²η²)) log((tσ̄²η² + 1)/α²))`. -/
@[paper_result "Equation (14)" (verdict := asStated)]
alias eq_14 := gauss_boundary_iff

/-- Theorem 4.3 is asymptotic; substitute: stacking needs within-period independence. With one
coin for two units, `Var(τ̂_1 + τ̂_2) = 16 > 8 = σ²_1 + σ²_2`. -/
@[paper_result "Theorem 4.3" (verdict := notFormalized) (severity := moderate)]
alias thm_4_3_coupled := panel_coupled_var
/-- Theorem 4.3, substitute: with independent coins the variance is `8 = σ²_1 + σ²_2`. -/
@[paper_result "Theorem 4.3" (verdict := notFormalized) (severity := moderate)]
alias thm_4_3_independent := panel_indep_var
/-- Theorem 4.3, substitute: in the stacked filtration the coupled design's propensity for unit 2
is `1`, so positivity fails. -/
@[paper_result "Theorem 4.3" (verdict := notFormalized) (severity := moderate)]
alias thm_4_3_positivity := panel_coupled_stacked_propensity
/-- Theorem 4.3, substitute: the coupled design's sum is still unbiased. -/
@[paper_result "Theorem 4.3" (verdict := notFormalized) (severity := moderate)]
alias thm_4_3_mean := panel_coupled_mean

/-! ### Section 5: proxy outcomes -/

/-- Eq. (9): the proxy estimator is the IPW estimator of the shifted outcomes `Y − Ŷ`. -/
@[paper_result "Equation (9)" (verdict := asStated)]
alias eq_9 := SeqDesign.shift_tauHat

/-- Eq. (10): the proxy variance estimate `γ̂²` is eq. (5) for the shifted outcomes `Y − Ŷ`. -/
@[paper_result "Equation (10)" (verdict := asStated)]
alias eq_10 := SeqDesign.shift_sigmaHatSq

/-- Eq. (12): `Var(τ̂^X ∣ F) ≤ γ² = (Y(1) − Ŷ)²/p + (Y(0) − Ŷ)²/(1 − p)`, Theorem 2.1 for the
shifted outcomes (Appendix B). -/
@[paper_result "Equation (12)" (verdict := asStated)]
alias eq_12 := SeqDesign.condVar_proxy_le

/-- Theorem 5.1 is asymptotic; substitute: subtracting a predictable proxy leaves `τ_t` unchanged
and `τ̂^X` conditionally unbiased, so Theorem 4.1 applies to `Y − Ŷ`. -/
@[paper_result "Theorem 5.1" (verdict := notFormalized)]
alias thm_5_1_unbiased := SeqDesign.condExp_proxy
/-- Theorem 5.1, substitute: the shifted design has the same effect. -/
@[paper_result "Theorem 5.1" (verdict := notFormalized)]
alias thm_5_1_effect := SeqDesign.shift_tau

/-! ### Appendix F: choosing `η` -/

/-- Appendix F: the printed derivative `f'(x) = −log((tx + 1)/α²)/(t²x²) + 1/(tx)` is right. -/
@[paper_result "Appendix F" (verdict := corrected) (severity := minor)]
alias app_F_deriv := hasDerivAt_etaObj
/-- Appendix F corrected: `f'(x) = 0` iff `(tx + 1)e^{−(tx+1)} = α²e^{−1}`, so
`η* = √((−W_{−1}(−α²e^{−1}) − 1)/t*)`. -/
@[paper_result "Appendix F" (verdict := corrected) (severity := minor)]
alias app_F_critical := etaObj_crit_iff
/-- Appendix F prints `α²e` for `α²e^{−1}`; at a solution of the printed equation
`f'(x) = −2/(t²x²) ≠ 0`. -/
@[paper_result "Appendix F" (verdict := corrected) (severity := minor)]
alias app_F_printed := etaObj_deriv_at_printed
/-- The printed equation has solutions (`α = √(2e^{−3})`, `t = x = 1`), where `f'(1) = −2`. -/
@[paper_result "Appendix F" (verdict := corrected) (severity := minor)]
alias app_F_printed_witness := etaObj_printed_witness

/-! ### Non-vacuity -/

/-- The fair-coin design `p ≡ 1/2` with deterministic outcomes is a `SeqDesign`: Assumption 2.1
and the hypotheses of Theorem 2.1 are satisfiable. -/
@[paper_witness "Assumption 2.1" "Theorem 2.1"]
alias witness_coin_design := coinDesign

/-- `Y(1) ≡ 1`, `Y(0) ≡ 0`, `p ≡ 1/2` satisfies `Bounded 2`, and Theorem C.1 holds there. -/
@[paper_witness "Theorem C.1" "Assumption 2.2"]
alias witness_C1 := coinDesign_fanWidth_bound

/-- `Y(1) ≡ 1`, `Y(0) ≡ −1`, `p ≡ 1/2` satisfies `Bounded 2`, so the corrected Theorem 3.2
applies to the design of the mirror counterexample. -/
@[paper_witness "Theorem 3.2"]
alias witness_3_2 := mirrorDesign_bounded
/-- Assumption 2.1 (lower half) holds for the fair-coin design with `Y(1) ≡ 1`, `Y(0) ≡ 0`. The
witness applies the alias itself: `SeqDesign.p_ge` is a structure projection, which the results
index does not record as a dependency. -/
@[paper_witness "Assumption 2.1"]
theorem witness_p_ge_applied (n : ℕ) (ω : ℕ → Bool) :
    WitnessApplied.D₁₀.ε ≤ WitnessApplied.D₁₀.p n ω :=
  assumption_2_1_lower _ n ω
/-- The hypotheses of `SeqDesign.condExp_tauHat` are satisfiable. -/
@[paper_witness "Theorem 2.1"]
alias witness_condExp_tauHat_applied := WitnessApplied.condExp_tauHat_model
/-- The hypotheses of `SeqDesign.measure_exists_VFun_ge_or_neg_le` are satisfiable. -/
@[paper_witness "Theorem 3.2"]
alias witness_measure_exists_VFun_ge_or_neg_le_applied :=
  WitnessApplied.measure_exists_VFun_ge_or_neg_le_model
/-- The hypotheses of `SeqDesign.shift_tauHat` are satisfiable. -/
@[paper_witness "Equation (9)"]
alias witness_shift_tauHat_applied := WitnessApplied.shift_tauHat_model
/-- The hypotheses of `SeqDesign.shift_sigmaHatSq` are satisfiable. -/
@[paper_witness "Equation (10)"]
alias witness_shift_sigmaHatSq_applied := WitnessApplied.shift_sigmaHatSq_model
/-- The hypotheses of `SeqDesign.condVar_proxy_le` are satisfiable. -/
@[paper_witness "Equation (12)"]
alias witness_condVar_proxy_le_applied := WitnessApplied.condVar_proxy_le_model

/-! ### Not formalized -/

/-- The coverage of a single confidence interval: a definition. -/
paper_not_formalized "Equation (1)"

/-- The validity of a confidence sequence, `P(∃ t, μ_t ∉ V_t) ≤ α`: a definition. The formal
results state this second form directly. -/
paper_not_formalized "Equation (2)"

/-- The nonlinear outcome model of the Section 6 simulation. -/
paper_not_formalized "Equation (11)"

/-- Strassen's strong approximation (cited), a step of Theorem 4.1's proof. It is printed with the
bound `σ_{j|j−1}` where the theorem gives the true conditional standard deviation; the text after
it notes that the bound only widens the sequence. -/
paper_not_formalized "Equation (15)"

/-- A step of Theorem 4.1's proof: eqs. (14) and (15) combined. -/
paper_not_formalized "Equation (16)"

/-- A step of Theorem 4.1's proof: the sequence with the true average variance `σ̄²_t`. -/
paper_not_formalized "Equation (17)"

/-- Asymptotic confidence sequences (Waudby-Smith et al. 2021): a coupled exact sequence whose
width ratio tends to `1` almost surely. Weak: with bounded outcomes any width that eventually
dominates the martingale law of the iterated logarithm qualifies at every `α`. -/
paper_not_formalized "Definition 4.1" (severity := remark)

/-- Part of Definition 4.1. -/
paper_not_formalized "Equation (6)"

/-- An almost-sure growth condition on `S̃_t`. Of the sufficient conditions stated after it,
`S̃_t/t → σ*²` needs `σ*² > 0`. -/
paper_not_formalized "Assumption 4.1" (severity := nit)

/-- Simulation. Its i.i.d. Gaussian outcomes violate Assumption 2.2 (their `limsup` is
infinite). -/
paper_not_formalized "Example 4.1" (severity := remark)

/-- A definition. The text says Theorem 3.2 formalizes a growing `N`; Lemma 4.2 does. -/
paper_not_formalized "Definition 4.2" (severity := nit)

/-- Theorem 4.1 with units in place of time; asymptotic. The reduction is right and inherits
Theorem 4.1's proof. -/
paper_not_formalized "Lemma 4.2"

/-- No interference across units. -/
paper_not_formalized "Assumption 4.2"

/-- Bounded outcomes and positivity in the panel. The bound `limsup Y_{i,t} ≤ M` lacks the
absolute value. -/
paper_not_formalized "Assumption 4.3" (severity := nit)

/-- The panel analogue of Assumption 4.1, with per-unit variance bounds. It does not give the
bound for the sum that stacking needs (see Theorem 4.3). -/
paper_not_formalized "Assumption 4.4"

/-- The panel estimand, the unit average of contemporaneous effects. -/
paper_not_formalized "Equation (8)"

/-- Assumption 4.1 for the proxy outcomes, plus a bound on the proxies. -/
paper_not_formalized "Assumption 5.1"

/-- Assumption 4.4 for the proxy outcomes. -/
paper_not_formalized "Assumption 5.2"

/-- Theorem 4.3 with proxy outcomes; asymptotic, with the same stacking gap. Its rate omits the
`1/n` that Theorem 4.3 has. -/
paper_not_formalized "Theorem 5.2" (severity := moderate)

/-- Simulation. The caption of Figure 3 says the effect diminishes to zero, but `μ = 20` is
fixed. -/
paper_not_formalized "Example 5.1" (severity := nit)

/-- Simulation. The propensity `Ȳ_1/(Ȳ_1 + Ȳ_0)` with Gaussian rewards can leave `(0, 1)` and the
rewards are unbounded, so Assumptions 2.1 and 2.2 can fail. -/
paper_not_formalized "Example A.1" (severity := remark)

/-- Simulation. The effect is stated as `0.10`, the running mean as "roughly −0.1", and the
conclusion as a negative effect. -/
paper_not_formalized "Example C.1" (severity := nit)

end Paper
end HamBojinovLindon
end ExperimentLib
